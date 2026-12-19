import checks.LowerPointComparison

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}

lemma lower_after_smoothing (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L)
    (ht : 0 < t) (x : ℝ) : lowerTrial a L t x ≤ pointV a L t x := by
  have h : ContinuousAt (fun η => lowerTrial a L (t+η) x) 0 := by
    have h₁ := (amplitude_derivative ha hL ht).continuousAt
    have h₂ : ContinuousAt (fun y => K y x) t := by
      unfold K
      fun_prop (disch := positivity)
    have hi : ContinuousAt (fun y => lowerTrial a L y x) t := h₁.mul h₂
    exact hi.comp_of_eq (continuousAt_const.add (continuousAt_id' _)) (add_zero _)
  have hi := (h.continuousWithinAt (s := Ioi 0)).tendsto
  rw [add_zero] at hi
  apply le_of_tendsto_of_tendsto hi (kernel_limit ha hL.le ht x)
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact lower_regularized ha hL hη ht x

lemma bracket_limit (ha : a ∈ Ioo (1:ℝ) 2) :
    Tendsto (fun L => lowerBracket a L 1) atTop (𝓝 ((γ a)⁻¹ * Form.Z^(a-1))) := by
  have hp := gamma_pos ha
  have e : (a-1) * (1 / ((3-a)/2)) = (γ a)⁻¹ := by
    apply mul_right_cancel₀ hp.ne'
    rw [inv_mul_cancel₀ hp.ne']
    have h : 0 < 3-a := by linarith [ha.2]
    rw [γ,p]
    have h' := sub_pos.mpr ha.1
    field_simp
    ring
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr ha.1)).add_const
    ((a-1)*Form.Z^(a-1)*(1/((3-a)/2)))
  have e₂ : (a-1)*Form.Z^(a-1)*(1/((3-a)/2)) = (γ a)⁻¹ * Form.Z^(a-1) := by
    rw [mul_right_comm,e]
  rw [zero_add] at h
  rw [← e₂]
  simpa only [lowerBracket,one_rpow,neg_sub] using h

theorem amplitude_limit (ha : a ∈ Ioo (1:ℝ) 2) :
    Tendsto (fun L => lowerAmplitude a L 1) atTop (𝓝 ((γ a)^(p a) * Form.Z⁻¹)) := by
  have h₁ := gamma_pos ha
  have h₂ := Form.Z_pos
  have h := (bracket_limit ha).rpow_const (p := -p a) (.inl (by positivity))
  rw [mul_rpow (by positivity) (by positivity),inv_rpow h₁.le,rpow_neg h₁.le,
    inv_inv,← rpow_mul h₂.le,show (a-1)*(-p a) = -1 by linarith only [p_mul ha.1],
    rpow_neg_one] at h
  exact h

end Details

end Manuscript

#print axioms Manuscript.Details.lower_after_smoothing
#print axioms Manuscript.Details.bracket_limit
#print axioms Manuscript.Details.amplitude_limit

