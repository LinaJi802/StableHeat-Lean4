import checks.TrueGradient
import checks.VerticalIncrement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma sigma_second (hA : 0 < A) :
    HasDerivAt (deriv q.σ) (-2*q.slope A/(q.B+A)) A := by
  have he : deriv q.σ =ᶠ[𝓝 A] q.slope := by
    filter_upwards [Ioi_mem_nhds hA] with x hx
    exact (sigma_deriv q (le_of_lt hx)).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  have hp := q.den hA.le
  refine ((hasDerivAt_const A (q.δ*q.B)).fun_div
    (((hasDerivAt_id' A).const_add q.B).pow 2) (by change (q.B+A)^2 ≠ 0; positivity)).congr_deriv ?_
  simp only [Tune.slope,Pi.pow_apply]
  field_simp
  ring

lemma second_width_bound (hA : 0 < A) (hw : A ≤ w) :
    |deriv (deriv q.σ) w| ≤ 2 / q.σ A := by
  have hp := hA.trans_le hw
  have hn := q.slope_pos hp.le
  have hd := q.den hp.le
  rw [(sigma_second q hp).deriv,neg_mul,neg_div,abs_neg,abs_of_pos (by positivity)]
  exact div_le_div₀ (by linarith [q.slope_le hp.le]) (by nlinarith [q.slope_le hp.le])
    (q.σ_pos hA) ((q.σ_le hA.le).trans (q.dB.trans (le_add_of_nonneg_right hp.le)))

lemma slope_change (hA : 0 < A) (hw : 0 < w) :
    |q.slope w-q.slope A| ≤ 2/q.σ A * |w-A| := by
  have hp : 0 < q.σ A := q.σ_pos hA
  have H (x) (hx : 0 < x) : HasDerivAt q.slope (-2*q.slope x/(q.B+x)) x := by
    apply (sigma_second q hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with r hr
    exact (sigma_deriv q (le_of_lt hr)).deriv.symm
  have hb (x) (hx : 0 < x) : ‖-2*q.slope x/(q.B+x)‖ ≤ 2/q.σ A := by
    have hs := q.slope_pos hx.le
    have hd := q.den hx.le
    rw [Real.norm_eq_abs,neg_mul,neg_div,abs_neg,abs_of_pos (by positivity)]
    exact div_le_div₀ (by linarith [q.slope_le hx.le]) (by nlinarith [q.slope_le hx.le])
      hp ((q.σ_le hA.le).trans (q.dB.trans (le_add_of_nonneg_right hx.le)))
  simpa only [Real.norm_eq_abs] using
    (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (H x hx).hasDerivWithinAt) hb (show A ∈ Ioi (0:ℝ) from hA) hw

end Details

end Manuscript

#print axioms Manuscript.Details.sigma_second
#print axioms Manuscript.Details.second_width_bound
#print axioms Manuscript.Details.slope_change

