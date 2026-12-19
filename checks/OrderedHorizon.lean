import checks.ZeroNormalized
import checks.Monotone

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {I : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


/-- Ordered solutions up to a common, arbitrary finite terminal time. -/
structure Horizon {a : ℝ} {P : Measure Ω} {ℱ : Filtration ℝ m} (N : Noise a P ℱ)
    (μ η : State) (X Y : Path Ω) (u v : Density Ω) (m₀ T : ℝ) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  term : 0 ≤ T
  high : Segment N μ X u T
  low : Segment N η Y v T
  order : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)
  pos : 0 < m₀
  init : mass μ - mass η = m₀

omit [IsProbabilityMeasure P] in
lemma Share.horizon (W : Share I m₀) : Horizon N μ η X Y u v m₀ 1 :=
  ⟨I.ha,zero_le_one,I.high,I.low,I.order,W.positive,W.init⟩

namespace Horizon
variable (H : Horizon N μ η X Y u v m₀ T)
local notation "Q₀" => bias P X Y m₀ T
local notation "Mₜ" => capital X Y
include H

omit [IsProbabilityMeasure P] in
lemma cap_read (ht : 0 ≤ t) :
    Measurable[ℱ t] (capital X Y t) :=
  (Twin.mass_meas.comp (H.high.adapted _ ht)).sub
    (Twin.mass_meas.comp (H.low.adapted _ ht))

lemma cap_int (ht : t ∈ Icc (0:ℝ) T) : Integrable (capital X Y t) P :=
  ((H.high.shrink ht.2).mass_bound ht.1).1.sub ((H.low.shrink ht.2).mass_bound ht.1).1

lemma diff_set (hs : 0 ≤ s) (hst : s ≤ t) (h₁ : t ≤ T)
    (hA : MeasurableSet[ℱ s] A)
    (hf : Data f) :
    (∫ ω in A, difference (X t ω) (Y t ω) f ∂P) =
      ∫ ω in A, difference (X s ω) (Y s ω) (Heat.P (t-s) f) ∂P := by
  have ht := hs.trans hst
  have hg := hf.propagate (t-s)
  unfold difference
  rw [integral_sub ((H.high.shrink h₁).eval_integrable ht hf).integrableOn ((H.low.shrink h₁).eval_integrable ht hf).integrableOn,
    integral_sub ((H.high.shrink (hst.trans h₁)).eval_integrable hs hg).integrableOn ((H.low.shrink (hst.trans h₁)).eval_integrable hs hg).integrableOn,
    (H.high.shrink h₁).mean_set H.ha hf hs hst hA,(H.low.shrink h₁).mean_set H.ha hf hs hst hA]

lemma cap_set (hs : 0 ≤ s) (hst : s ≤ t) (h₁ : t ≤ T)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, capital X Y t ω ∂P) = ∫ ω in A, capital X Y s ω ∂P := by
  simpa only [capital,difference,eval_one,P_const,show Heat.P (t-s) (fun _ => 1) = fun _ => 1
    from funext (P_const _ _)] using H.diff_set hs hst h₁ hA (constant_data zero_le_one)


omit [IsProbabilityMeasure P] in
lemma nn (ht : t ∈ Icc (0:ℝ) T) : 0 ≤ᵐ[P] Mₜ t :=
  H.order.mono fun _ h => sub_nonneg.mpr (mass_le (h t ht))

omit [IsProbabilityMeasure P] in
lemma cap0 : ∀ᵐ ω ∂P, Mₜ 0 ω = m₀ := by
  filter_upwards [H.high.initial,H.low.initial] with ω hx hy
  rw [capital,hx,hy,H.init]

lemma mean (ht : t ∈ Icc (0:ℝ) T) : (∫ ω, Mₜ t ω ∂P) = m₀ := by
  simpa only [Measure.restrict_univ,integral_const,probReal_univ,one_smul] using
    (H.cap_set (s := 0) le_rfl ht.1 ht.2 MeasurableSet.univ).trans
      (setIntegral_congr_ae MeasurableSet.univ (H.cap0.mono fun _ h _ => h))

end Horizon

end StableHeat.Growth

#print axioms StableHeat.Growth.Share.horizon
#print axioms StableHeat.Growth.Horizon.diff_set
#print axioms StableHeat.Growth.Horizon.cap_set
#print axioms StableHeat.Growth.Horizon.mean

