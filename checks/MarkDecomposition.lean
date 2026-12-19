import checks.DirectedIncrement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma linearized_width (A : ℝ) (D e j : ℝ) :
    q.rem D A (D+e) (A+j) =
      slack D (q.σ A) (D+e) (q.σ A + q.slope A*j) +
      (smoothAbs (q.σ (A+j)) (D+e) - smoothAbs (q.σ A + q.slope A*j) (D+e)) := by
  rw [Tune.rem,add_sub_cancel_left,add_sub_cancel_left,slack_inc]
  unfold Tune.φ Tune.grad smoothAbs proj
  ring

/-- Affine displacement, midpoint inequality, then the exact cost of
replacing the width by its tangent. This also covers a zero signed jump. -/
theorem resolve_mark (hA : 0 < A) (hj : 0 ≤ j) (hl : 0 ≤ ℓ)
    (D : ℝ) (he : e = ι * |e|) :
    q.localRem D A e j ℓ ≤
      (1/2)*(scalarRemainder (q.σ A) D ι (2*|e| *ℓ)
        + verticalError (q.σ A) D (q.slope A*j*ℓ))
      + q.slope A * cost (q.B+A) (j*ℓ) := by
  have hb := q.σ_pos hA
  have ht := (tangent_error q (D+e*ℓ) hA.le (mul_nonneg hj hl)).2.2
  rw [(sigma_deriv q hA.le).deriv] at ht
  rw [Tune.localRem,linearized_width q A,horizontal_eq hb D ℓ he,
    vertical_eq hb,mul_assoc (q.slope A) j]
  refine add_le_add ?_ ht
  linarith only [midpoint D (q.σ A) (e*ℓ) (q.slope A*(j*ℓ))]

end Details

end Manuscript

#print axioms Manuscript.Details.linearized_width
#print axioms Manuscript.Details.resolve_mark

