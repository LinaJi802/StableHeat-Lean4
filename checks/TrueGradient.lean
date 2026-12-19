import checks.SmoothAbsolute

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

def Phi (p : ℝ × ℝ) := q.φ p.1 p.2

theorem true_gradient (D) (ha : 0 < A) :
    DifferentiableAt ℝ (Phi q) (D,A) ∧
    ∀ p, fderiv ℝ (Phi q) (D,A) p = q.grad D A p.1 p.2 := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := (D,A))
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := (D,A))
  have hb := (sigma_deriv q ha.le).comp_hasFDerivAt (D,A) hy
  have hp := q.σ_pos ha
  have hu := (((hx.pow 2).add (hb.pow 2)).sqrt
    (show D^2+q.σ A^2 ≠ 0 by positivity)).sub hb
  have hh : HasFDerivAt (Phi q) _ (D,A) := hu
  refine ⟨hh.differentiableAt,fun p => ?_⟩
  rw [hh.fderiv]
  simp [Tune.grad,nx,ny,N]
  ring

theorem rem_derivative (D z w) (ha : 0 < A) :
    q.rem D A z w =
      Phi q (z,w) - Phi q (D,A) - fderiv ℝ (Phi q) (D,A) ((z,w)-(D,A)) := by
  rw [(true_gradient q D ha).2]
  rfl

theorem rem_difference (D z) (ha : 0 < A) (hw : 0 ≤ w) :
    q.rem D A z w - slack D (q.σ A) z (q.σ w) =
      (1-ny D (q.σ A)) * (q.σ A + deriv q.σ A*(w-A)-q.σ w) ∧
    0 ≤ q.rem D A z w - slack D (q.σ A) z (q.σ w) := by
  refine ⟨?_,sub_nonneg.mpr (q.bregman _ _ ha.le hw)⟩
  rw [(sigma_deriv q ha.le).deriv,q.rem_eq]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.true_gradient
#print axioms Manuscript.Details.rem_derivative
#print axioms Manuscript.Details.rem_difference

