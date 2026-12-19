import checks.DifferenceWeight

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

def squareLoss (d z : ℝ) := z^2 - (shifted d z)^2
def cappedSquare (R z : ℝ) := (min z R)^2
def cappedLoss (d R z : ℝ) := cappedSquare R z - cappedSquare R (shifted d z)

lemma loss_identity (d z : ℝ) : squareLoss d z = 2*(min z d*z) - (min z d)^2 := by
  unfold squareLoss shifted
  rcases le_total z d with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left h]; ring
  · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right h]; ring

lemma capped_int (ha : a ∈ Ioo (1:ℝ) 2) (hR : 0 < R) :
    Integrable (cappedSquare R) (nu a) :=
  Integrable.of_integral_ne_zero ((Cut.quadratic ha hR).trans_ne (Cut.err_pos ha hR).ne')

theorem squareLoss_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    Integrable (squareLoss d) (nu a) ∧
    (∫ z, squareLoss d z ∂nu a) = 2*mixed a d - Cut.err a d := by
  have hi := Integrable.of_integral_ne_zero ((mixed_mean ha hd).trans_ne (mixed_pos ha hd).ne')
  have hj : Integrable (fun z => (min z d)^2) (nu a) := capped_int ha hd
  rw [show squareLoss d = fun z => 2*(min z d*z) - (min z d)^2 from funext (loss_identity d)]
  refine ⟨(hi.const_mul 2).sub hj,?_⟩
  rw [integral_sub (hi.const_mul 2) hj,integral_const_mul,mixed_mean ha hd,Cut.quadratic ha hd]

lemma capped_mono (hR : 0 ≤ R) (h : 0 ≤ y) (hle : y ≤ z) :
    cappedSquare R y ≤ cappedSquare R z :=
  pow_le_pow_left₀ (le_min h hR) (min_le_min_right R hle) 2

lemma capped_comparison (hd : 0 ≤ d) (hR : 0 ≤ R) (hz : 0 ≤ z) :
    0 ≤ cappedLoss d R z ∧ cappedLoss d R z ≤ squareLoss d z := by
  have hp : 0 ≤ shifted d z := le_max_right _ _
  have he := shifted_le hd hz
  refine ⟨sub_nonneg.mpr (capped_mono hR hp he),?_⟩
  unfold cappedLoss cappedSquare squareLoss
  rcases le_total (shifted d z) R with h|h
  · rw [min_eq_left h]
    exact sub_le_sub (pow_le_pow_left₀ (le_min hz hR) (min_le_left _ _) 2) le_rfl
  · rw [min_eq_right h,min_eq_right (h.trans he),sub_self]
    exact sub_nonneg.mpr (pow_le_pow_left₀ hp he 2)

end Details

end Manuscript

#print axioms Manuscript.Details.loss_identity
#print axioms Manuscript.Details.capped_int
#print axioms Manuscript.Details.squareLoss_mean
#print axioms Manuscript.Details.capped_mono
#print axioms Manuscript.Details.capped_comparison

