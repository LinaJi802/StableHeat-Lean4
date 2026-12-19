import StableHeat.Capital.Law

/-! Transfer of expectations on past events and positivity of the difference. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include q₀


lemma restrict (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable[ℱ t] U) (hA : MeasurableSet[ℱ t] A) :
    (∫ ω in A, U ω ∂Q₀) = (∫ ω in A, Mₜ t ω * U ω ∂P)/m₀ := by
  have ha := ℱ.le _ _ hA
  rw [← integral_indicator ha,q₀.expect ht (hm.indicator hA),← integral_indicator ha]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : ω ∈ A <;> simp [h]

lemma event (ht : t ∈ Icc (0:ℝ) 1) (hA : MeasurableSet[ℱ t] A) :
    (Q₀).real A = (∫ ω in A, Mₜ t ω ∂P)/m₀ := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    q₀.restrict ht (measurable_const (a := (1:ℝ))) hA

omit q₀ [IsProbabilityMeasure P] in
lemma ae {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂Q₀, p ω :=
  (withDensity_absolutelyContinuous _ _).ae_le hp

lemma pos (ht : t ∈ Icc (0:ℝ) 1) : ∀ᵐ ω ∂Q₀, 0 < Mₜ t ω := by
  let _ := q₀.prob
  have hh := H.cap_read ht.1
  have hm := measurableSet_le hh (measurable_const (a := (0:ℝ)))
  have hi := q₀.event ht hm
  have he : (∫ ω in {ω | Mₜ t ω ≤ 0}, Mₜ t ω ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (H.capital_nn ht),
      ae_restrict_mem (ℱ.le _ _ hm)] with ω hv hw
    exact le_antisymm hw hv
  rw [he,zero_div] at hi
  rw [ae_iff]
  simpa only [not_lt] using ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hi)

lemma event_le (ht : t ∈ Icc (0:ℝ) 1) (hA : MeasurableSet[ℱ t] A)
    (hb : ∀ᵐ ω ∂P, ω ∈ A → Mₜ t ω ≤ C) : (Q₀).real A ≤ P.real A * C / m₀ := by
  rw [q₀.event ht hA,← smul_eq_mul,← setIntegral_const]
  exact div_le_div_of_nonneg_right (integral_mono_ae (H.cap_int ht).integrableOn
    (integrable_const _) ((ae_restrict_iff' (ℱ.le _ _ hA)).mpr hb)) q₀.positive.le

lemma event_ge (ht : t ∈ Icc (0:ℝ) 1) (hA : MeasurableSet[ℱ t] A)
    (hb : ∀ᵐ ω ∂P, ω ∈ A → C ≤ Mₜ t ω) : P.real A * C / m₀ ≤ (Q₀).real A := by
  rw [q₀.event ht hA,← smul_eq_mul,← setIntegral_const]
  exact div_le_div_of_nonneg_right (integral_mono_ae (integrable_const _)
    (H.cap_int ht).integrableOn ((ae_restrict_iff' (ℱ.le _ _ hA)).mpr hb)) q₀.positive.le

end Share
end StableHeat.Growth
