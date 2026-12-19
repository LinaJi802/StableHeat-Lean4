import checks.ExcessProbability

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}

lemma sqMark_meas (ξ) : Measurable (sqMark ξ) := by unfold sqMark;fun_prop
lemma fourthMark_meas (ξ) : Measurable (fourthMark ξ) := by unfold fourthMark;fun_prop

def moment2 (X Y : Path Ω) (ξ t : ℝ) (w : Ω) :=
  (normalizedPositive X Y (sqMark ξ) t w).toReal

def moment4 (X Y : Path Ω) (ξ t : ℝ) (w : Ω) :=
  (normalizedPositive X Y (fourthMark ξ) t w).toReal

namespace PinnedLaw
variable (B : PinnedLaw Q ℱ X Y ξ)
include B


lemma mean2 (ht : t ∈ Icc (0:ℝ) 1) :
    (∫⁻ w, normalizedPositive X Y (sqMark ξ) t w ∂Q) = ENNReal.ofReal t := by
  rw [B.origin t ht _ (sqMark_meas ξ),heat_sq ht.1]
  simp [sqMark]

lemma mean4 (ht : t ∈ Icc (0:ℝ) 1) :
    (∫⁻ w, normalizedPositive X Y (fourthMark ξ) t w ∂Q) = ENNReal.ofReal (3*t^2) :=
  (B.origin t ht _ (fourthMark_meas ξ)).trans (heat_fourth ht.1 _)

lemma finite2 (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂Q, normalizedPositive X Y (sqMark ξ) t w < ∞ :=
  ae_lt_top' (B.measurable _ ht _ (sqMark_meas ξ))
    ((B.mean2 ht).trans_ne ENNReal.ofReal_ne_top)

lemma finite4 (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂Q, normalizedPositive X Y (fourthMark ξ) t w < ∞ :=
  ae_lt_top' (B.measurable _ ht _ (fourthMark_meas ξ))
    ((B.mean4 ht).trans_ne ENNReal.ofReal_ne_top)

lemma moments (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (moment2 X Y ξ t) Q ∧ (∫ w, moment2 X Y ξ t w ∂Q) = t ∧
    Integrable (fun w => moment2 X Y ξ t w ^ 2) Q ∧
    (∫ w, moment2 X Y ξ t w ^ 2 ∂Q) ≤ 3*t^2 := by
  have hm := B.measurable _ ht _ (sqMark_meas ξ)
  have hf := B.measurable _ ht _ (fourthMark_meas ξ)
  have hi : Integrable (moment2 X Y ξ t) Q :=
    integrable_toReal_of_lintegral_ne_top hm ((B.mean2 ht).trans_ne ENNReal.ofReal_ne_top)
  have hj : Integrable (moment4 X Y ξ t) Q :=
    integrable_toReal_of_lintegral_ne_top hf ((B.mean4 ht).trans_ne ENNReal.ofReal_ne_top)
  have hh : ∀ᵐ w ∂Q, moment2 X Y ξ t w ^ 2 ≤ moment4 X Y ξ t w := by
    filter_upwards [B.ordered,B.positive _ ht,B.finite2 ht,B.finite4 ht] with w ho hp h2 h4
    let _ := excessLaw_prob (ho _ ht) hp
    unfold moment2 moment4
    rw [normalized_eq] at h2 h4
    rw [normalized_eq,normalized_eq]
    exact square_fourth h2.ne h4.ne
  have hk : Integrable (fun w => moment2 X Y ξ t w ^ 2) Q :=
    hj.mono' (hi.aestronglyMeasurable.pow 2) (hh.mono fun _ h => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact h)
  refine ⟨hi,?_,hk,(integral_mono_ae hk hj hh).trans_eq ?_⟩
  · rw [show moment2 X Y ξ t = fun w => (normalizedPositive X Y (sqMark ξ) t w).toReal from rfl,
      integral_toReal hm (B.finite2 ht),B.mean2 ht,ENNReal.toReal_ofReal ht.1]
  · unfold moment4
    rw [integral_toReal hf (B.finite4 ht),B.mean4 ht,ENNReal.toReal_ofReal (by positivity)]

end PinnedLaw

end StableHeat.Growth

#print axioms StableHeat.Growth.PinnedLaw.moments

