import checks.VariationGradient
import checks.Endpoints
import checks.Localization
import checks.GaussianPairing

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
open Manuscript.Details (generator curve_rule)

def magnify (a ε t z : ℝ) := t^p a * exp (z^2/2) * pulse a ε

lemma magnify_z (a ε t z) :
    HasDerivAt (magnify a ε t) (z*magnify a ε t z) z := by
  have he : HasDerivAt (fun x : ℝ => exp (x^2/2)) (z*exp (z^2/2)) z := by
    apply ((((hasDerivAt_id' z).pow 2).div_const 2).exp).congr_deriv
    simp only [Pi.pow_apply]
    ring
  apply ((he.const_mul (t^p a)).mul_const (pulse a ε)).congr_deriv
  unfold magnify
  ring

def gauge (a ε t : ℝ) (g : ℝ → ℝ) (z : ℝ) := magnify a ε t z * g (√t*z)

lemma gauge_z (hg : Differentiable ℝ g) (a ε t z) :
    HasDerivAt (gauge a ε t g) (magnify a ε t z *
      (z*g (√t*z) + √t*deriv g (√t*z))) z := by
  have hd := (hg (√t*z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_mul (√t))
  apply ((magnify_z a ε t z).mul hd).congr_deriv
  simp only [Function.comp_apply]
  ring

lemma gauge_zz (hg : Differentiable ℝ g) (hd : Differentiable ℝ (deriv g))
    (a ε t z) :
    HasDerivAt (deriv (gauge a ε t g)) (magnify a ε t z *
      ((z^2+1)*g (√t*z) + 2*z*√t*deriv g (√t*z) + (√t)^2 * lap g (√t*z))) z := by
  have hh := (hasDerivAt_id' z).const_mul (√t)
  have h₁ := (hg (√t*z)).hasDerivAt.comp z hh
  have h₂ := (hd (√t*z)).hasDerivAt.comp z hh
  have he : deriv (gauge a ε t g) = fun y => magnify a ε t y *
      (y*g (√t*y) + √t*deriv g (√t*y)) := funext fun _ => (gauge_z hg _ _ _ _).deriv
  rw [he]
  apply ((magnify_z a ε t z).mul (((hasDerivAt_id' z).mul h₁).add
    (h₂.const_mul (√t)))).congr_deriv
  simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply,lap]
  ring

end StableHeat.Mix

#print axioms StableHeat.Mix.magnify_z
#print axioms StableHeat.Mix.gauge_z
#print axioms StableHeat.Mix.gauge_zz

