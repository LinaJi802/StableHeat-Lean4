import checks.OrderedHorizon

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {I : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Horizon
variable (H : Horizon N μ η X Y u v m₀ T)
local notation "Q₀" => bias P X Y m₀ T
local notation "Mₜ" => capital X Y
include H

omit [IsProbabilityMeasure P] in
lemma density (ht : t ∈ Icc (0:ℝ) T) : ∀ᵐ ω ∂P, 0 ≤ Mₜ t ω / m₀ :=
  (H.nn ht).mono fun _ h => div_nonneg h H.pos.le

lemma prob : IsProbabilityMeasure Q₀ := by
  have hT : T ∈ Icc (0:ℝ) T := ⟨H.term,le_rfl⟩
  constructor
  rw [bias,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((H.cap_int hT).div_const _) (H.density hT),
    integral_div,H.mean hT,div_self H.pos.ne',ENNReal.ofReal_one]

lemma event (ht : t ∈ Icc (0:ℝ) T) (hA : MeasurableSet[ℱ t] A) :
    (Q₀).real A = (∫ w in A, Mₜ t w ∂P)/m₀ := by
  have hT : T ∈ Icc (0:ℝ) T := ⟨H.term,le_rfl⟩
  rw [measureReal_def,bias,withDensity_apply _ (ℱ.le _ _ hA),
    ← ofReal_integral_eq_lintegral_ofReal ((H.cap_int hT).div_const _).integrableOn
      (ae_restrict_of_ae (H.density hT)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (H.density hT))),
    integral_div,H.cap_set ht.1 ht.2 le_rfl hA]

omit [IsProbabilityMeasure P] in
lemma rescale (ht : t ∈ Icc (0:ℝ) 1) : t*T ∈ Icc (0:ℝ) T :=
  ⟨mul_nonneg ht.1 H.term,mul_le_of_le_one_left H.term ht.2⟩

omit H [IsProbabilityMeasure P] in
lemma time_ratio (ht : t ∈ Icc (0:ℝ) T) : t/T ∈ Icc (0:ℝ) 1 ∧ t/T*T = t := by
  rcases (ht.1.trans ht.2).eq_or_lt with h|h
  · rw [← h,← ht.1.antisymm (ht.2.trans h.ge)]
    simp
  exact ⟨⟨div_nonneg ht.1 h.le,(div_le_one h).mpr ht.2⟩,div_mul_cancel₀ _ h.ne'⟩

omit [IsProbabilityMeasure P] in
lemma right : ∀ᵐ w ∂Q₀, IsRightContinuous (fun r => Mₜ (max r 0 * T) w) := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [H.high.cadlag,H.low.cadlag] with w hw hv
  have hr := capital_right hw hv
  rcases H.term.eq_or_lt with h|h
  · simp only [← h,mul_zero]
    exact fun _ => continuousWithinAt_const
  intro r
  simp_rw [max_mul_of_nonneg _ _ h.le,zero_mul]
  exact (hr (r*T)).comp (f := fun q => q*T)
    (show ContinuousWithinAt (fun q : ℝ => q*T) (Ioi r) r by fun_prop)
    (fun _ hq => mul_lt_mul_of_pos_right hq h)

end Horizon

end StableHeat.Growth

#print axioms StableHeat.Growth.Horizon.prob
#print axioms StableHeat.Growth.Horizon.event
#print axioms StableHeat.Growth.Horizon.time_ratio
#print axioms StableHeat.Growth.Horizon.right

