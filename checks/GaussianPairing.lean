import StableHeat.Heat.Stein
import StableHeat.Heat.Deficit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

/-- Ornstein–Uhlenbeck generator and the expression with killing. -/
def generator (g : ℝ → ℝ) (x : ℝ) := deriv (deriv g) x/2 - x*deriv g x/2

def killed (a : ℝ) (g : ℝ → ℝ) (x : ℝ) := -generator g x + StableHeat.W a x * g x

lemma bounded_product {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hk : HasCompactSupport f) : Heat.BB (fun x => f x*g x) := by
  have hc := hf.mul hg
  obtain ⟨C,hC⟩ := (hk.mul_right (f' := g)).exists_bound_of_continuous hc
  exact ⟨hc.measurable,C,fun x => by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hC x⟩

open scoped ContDiff in
/-- Lines 508–511. It suffices that the first test has compact support. -/
theorem pairing {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) :
    (∫ x, f x * (-generator g x) ∂gaussianReal 0 1) =
      1/2 * ∫ x, deriv f x * deriv g x ∂gaussianReal 0 1 := by
  obtain ⟨df,hf'⟩ := contDiff_infty_iff_deriv.mp hf
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  obtain ⟨dg,hg''⟩ := contDiff_infty_iff_deriv.mp hg'
  have h := bounded_product hf.continuous hg'.continuous hk
  have i := bounded_product hf'.continuous hg'.continuous hk.deriv
  have j := bounded_product hf.continuous hg''.continuous hk
  have hi := Heat.stein h (i.add j) (fun x => (df x).hasDerivAt.mul (dg x).hasDerivAt)
  change (∫ x, x * (f x * deriv g x) ∂Form.m) =
    (∫ x, deriv f x * deriv g x + f x * deriv (deriv g) x ∂Form.m) at hi
  rw [integral_add i.integrable j.integrable] at hi
  calc
    _ = 1/2 * (∫ x, x * (f x * deriv g x) - f x * deriv (deriv g) x ∂Form.m) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      unfold generator
      ring
    _ = _ := by rw [integral_sub (Heat.gaussian_linear h) j.integrable,hi,add_sub_cancel_right]

end Details

end Manuscript

#print axioms Manuscript.Details.generator
#print axioms Manuscript.Details.killed
#print axioms Manuscript.Details.pairing

