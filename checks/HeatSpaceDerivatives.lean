import checks.SignedHeatDerivative

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

lemma heat_space (ht : 0 < t) (x y) :
    HasDerivAt (heatTest t x) (K t (y-x)*(-(y-x)/t)) y := by
  have hd := ((((((hasDerivAt_id' y).sub_const x).pow 2).neg).div_const (2*t)).exp).const_mul
    (Form.Z / √t)
  apply hd.congr_deriv
  unfold K
  simp only [Pi.neg_apply,Pi.pow_apply]
  push_cast
  field_simp

theorem heat_laplacian (ht : 0 < t) (x y) :
    (1/2:ℝ) * SPDE.lap (heatTest t x) y = kernelSlope t (y-x) := by
  have hd := (heat_space ht x y).mul (((hasDerivAt_id' y).sub_const x).neg.div_const t)
  have he : deriv (heatTest t x) = fun z => K t (z-x)*(-(z-x)/t) :=
    funext fun z => (heat_space ht x z).deriv
  change (1/2:ℝ) * deriv (deriv (heatTest t x)) y = _
  rw [he]
  have hs : deriv (fun z => K t (z-x) * (-(z-x)/t)) y = _ := hd.deriv
  rw [hs,kernelSlope,heatTest,K]
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem kernel_PDE (ht : 0 < t) (x y) :
    deriv (fun r => heatTest r x y) t = (1/2:ℝ)*SPDE.lap (heatTest t x) y :=
  (kernel_slope ht (y-x)).deriv.trans (heat_laplacian ht x y).symm

end Details

end Manuscript

#print axioms Manuscript.Details.heat_space
#print axioms Manuscript.Details.heat_laplacian
#print axioms Manuscript.Details.kernel_PDE

