import checks.VerifiedOptionalStop
import checks.LikelihoodRate
import checks.ScaledLevy

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem entropy_constant (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hD : 0 < D) (hr : 0 ≤ r) :
    (∫ q, field a V f g (entropyRate D) q ∂dI a r) ≤
      ((1-8/9)^2/(2*(8/9))) * J a D r V f g ∧
      ((1-8/9)^2/(2*(8/9))) * J a D r V f g = J a D r V f g / 144 := by
  rw [full_integral hr]
  have he : ((1-8/9)^2/(2*(8/9))) * J a D r V f g = J a D r V f g / 144 := by ring
  exact ⟨(likelihood_rates S ha hv hD hr).1.2.2.trans_eq he.symm,he⟩

theorem exact_residual (hb : b ∈ Icc (8/9:ℝ) 1) (hw : 0 ≤ w) :
    0 ≤ (1+b*w)*log (1+w)-w ∧
    (1+b*w)*log (1+w)-w ≤ w*log (1+w) ∧
    w*log (1+w) ≤ (1+w)*log (1+w)^2 := by
  have hh : 0 < 1+w := by linarith
  have hn := Real.log_nonneg (le_add_of_nonneg_right hw)
  have h₁ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hh) hh.le
  rw [mul_sub,mul_inv_cancel₀ hh.ne'] at h₁
  exact ⟨(mul_nonneg (by norm_num) (quad_nn hw)).trans (residual_bounds hb hw).1,
    by linarith only [mul_le_mul_of_nonneg_right hb.2 (mul_nonneg hw hn),
      log_one_add_le_self (by linarith : -1 < w)],
    by linarith only [mul_le_mul_of_nonneg_right h₁ hn]⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.entropy_constant
#print axioms StableHeat.Growth.Sampling.exact_residual

