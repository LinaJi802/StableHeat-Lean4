import StableHeat.Poisson.Deterministic

/-! Working with conditional means via integrals on events. -/
noncomputable section
namespace StableHeat.Poisson
open MeasureTheory Set Real Filter
open scoped ENNReal
variable {Ω : Type*} {𝓖 : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {s t : ℝ} {X Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma split_event {A B : Set Ω} [DecidablePred (· ∈ B)] (hB : MeasurableSet B)
    (hX : Integrable X P) (hY : Integrable Y P) :
    (∫ ω in A, B.piecewise X Y ω ∂P) =
      (∫ ω in A ∩ B, X ω ∂P) + ∫ ω in A \ B, Y ω ∂P := by
  rw [integral_piecewise hB hX.integrableOn.integrableOn hY.integrableOn.integrableOn,
    Measure.restrict_restrict hB,Measure.restrict_restrict hB.compl,inter_comm B,
    inter_comm Bᶜ,sdiff_eq]

def UnitMean (P : Measure Ω) (𝓖 : MeasurableSpace Ω) (X : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ X ω) ∧ ∀ A, MeasurableSet[𝓖] A → (∫ ω in A, X ω ∂P) = P.real A

namespace UnitMean

lemma one (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ m) (s : ℝ) :
    UnitMean P (ℱ s) (fun _ => 1) :=
  ⟨fun _ => zero_le_one, fun _ _ => by rw [setIntegral_const,smul_eq_mul,mul_one]⟩

lemma integral (h : UnitMean P 𝓖 X) : (∫ ω, X ω ∂P) = 1 := by
  simpa using h.2 _ MeasurableSet.univ

lemma integrable (h : UnitMean P 𝓖 X) : Integrable X P := integrable_of_integral_eq_one h.integral

lemma restrict (h : UnitMean P 𝓖 Y) (hg : 𝓖 ≤ m) :
    (P.withDensity (fun ω => ENNReal.ofReal (Y ω))).trim hg = P.trim hg := by
  refine @Measure.ext _ 𝓖 _ _ fun A hA => ?_
  rw [trim_measurableSet_eq hg hA,trim_measurableSet_eq hg hA,
    withDensity_apply _ (hg _ hA),
    ← ofReal_integral_eq_lintegral_ofReal h.integrable.integrableOn
      (ae_of_all _ fun ω => h.1 ω), h.2 _ hA,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma average (h : UnitMean P 𝓖 Y) (hg : 𝓖 ≤ m) (hx : Measurable[𝓖] X) :
    (∫ ω, X ω * Y ω ∂P) = ∫ ω, X ω ∂P := by
  let μ := P.withDensity (fun ω => ENNReal.ofReal (Y ω))
  have step : (∫ ω, X ω ∂μ) = ∫ ω, X ω ∂P := by
    rw [integral_trim hg hx.stronglyMeasurable, show μ.trim hg = P.trim hg from h.restrict hg,
      ← integral_trim hg hx.stronglyMeasurable]
  rw [← step]
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul₀ h.integrable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun ω => by
    simp only [ENNReal.toReal_ofReal (h.1 ω),smul_eq_mul,mul_comm])

lemma mul (h : UnitMean P (ℱ s) X) (k : UnitMean P (ℱ t) Y)
    (hst : s ≤ t) (hx : Measurable[ℱ t] X) : UnitMean P (ℱ s) (fun ω => X ω * Y ω) := by
  refine ⟨fun ω => mul_nonneg (h.1 ω) (k.1 ω),fun A hA => ?_⟩
  have hb := ℱ.le s _ hA
  rw [← h.2 A hA,← integral_indicator hb,← integral_indicator hb]
  convert k.average (ℱ.le _) (hx.indicator (ℱ.mono hst _ hA)) using 1
  exact integral_congr_ae (.of_forall fun ω => by by_cases hω : ω ∈ A <;> simp [hω])

lemma piece {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet[ℱ s] A)
    (h : UnitMean P (ℱ s) X) (k : UnitMean P (ℱ s) Y) :
    UnitMean P (ℱ s) (A.piecewise X Y) := by
  constructor
  · intro ω
    by_cases hω : ω ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hω]; exact h.1 _
    · rw [piecewise_eq_of_notMem _ _ _ hω]; exact k.1 _
  intro B hB
  rw [split_event (ℱ.le _ _ hA) h.integrable k.integrable,
    h.2 _ (hB.inter hA), k.2 _ (hB.diff hA), measureReal_inter_add_sdiff (ℱ.le _ _ hA)]

end UnitMean
end StableHeat.Poisson
