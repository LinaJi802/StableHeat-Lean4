import checks.TrueGradient
import checks.GradientVariation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

def shiftPhi (ε : ℝ) (p : ℝ × ℝ) := q.φ p.1 (p.2+ε)

lemma shift_smooth (D ε : ℝ) (ha : 0 < A+ε) :
    ContDiffAt ℝ 2 (shiftPhi q ε) (D,A) := by
  have hf : ContDiffAt ℝ 2 (@Prod.fst ℝ ℝ) (D,A) := contDiffAt_fst
  have hg : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => p.2+ε) (D,A) :=
    contDiffAt_snd.add contDiffAt_const
  have hσ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => q.σ (p.2+ε)) (D,A) :=
    (contDiffAt_const.mul hg).div (contDiffAt_const.add hg) (q.den ha.le).ne'
  have hp := q.σ_pos ha
  exact (((hf.pow 2).add (hσ.pow 2)).sqrt
    (show D^2+q.σ (A+ε)^2 ≠ 0 by positivity)).sub hσ

lemma shift_gradient (D ε : ℝ) (ha : 0 < A+ε) (p : ℝ × ℝ) :
    fderiv ℝ (shiftPhi q ε) (D,A) p = q.grad D (A+ε) p.1 p.2 := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) (D,A)).add_const ((0,ε) : ℝ × ℝ)
  have hp : HasFDerivAt (Phi q) (fderiv ℝ (Phi q) (D,A+ε)) ((D,A) + ((0,ε) : ℝ × ℝ)) := by
    simpa using (true_gradient q D ha).1.hasFDerivAt
  have hc := hp.comp (D,A) ht
  have he : Phi q ∘ (fun t : ℝ × ℝ => id t + (0,ε)) = shiftPhi q ε := by
    ext t; simp [shiftPhi,Phi]
  rw [he] at hc
  rw [hc.fderiv]
  exact (true_gradient q D ha).2 p

end Details

end Manuscript

#print axioms Manuscript.Details.shift_smooth
#print axioms Manuscript.Details.shift_gradient

