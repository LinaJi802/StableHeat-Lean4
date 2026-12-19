import StableHeat.Gap.Short

/-! First order effect of the potential in Gaussian coordinates. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


def rate (u : SpaceTime) (r t y : ℝ) := (u t y - P (t-r) (u r) y)/(t-r)

lemma rate_eq (u : SpaceTime) (r t : ℝ) : changeRate u r t = renorm t (rate u r t) := by
  ext x
  unfold changeRate state step renorm rate
  rw [← sub_div,div_right_comm]

namespace Family
variable {Q : Frame a} (H : Family Q s T u D)
include H

lemma rate_limit (hr : r ∈ Ioo s T) (x : ℝ) :
    Tendsto (fun t => changeRate u r t x) (𝓝[>] r) (𝓝 (sourceRate a r (state u r) x)) := by
  have hp := H.hs.trans hr.1
  obtain ⟨_,h⟩ := H.bounded
  have he := avg_source H.sol.seg h hr.1.le hr.2 x (fun hτ hτ' hY =>
    H.source_cont ⟨hr.1,hr.2.le⟩ hτ hτ' hY)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] r) (𝓝 r) := nhdsWithin_le_nhds
  have hu := he.div (K_limit hp ht x) (K_pos hp _).ne'
  have e : kill a u r (√r*x)/K r (√r*x) = sourceRate a r (state u r) x := by
    rw [kill,Mix.potential,mul_div_cancel_left₀ _ (sqrt_pos_of_pos hp).ne',
      sourceRate,state,renorm]
    ring
  unfold kill at e
  rw [e] at hu
  simp_rw [rate_eq]
  exact hu

lemma rate_bd (hr : r ∈ Ioo s T) (ht : t ∈ Icc s T) (hrt : r < t) (htr : t ≤ 2*r) (x) :
    |rate u r t x| ≤
      (StableHeat.W a 0/s*D*(2^Lambda a*√(3/2))) * wide (Lambda a) t x := by
  have hh := sub_pos.mpr hrt
  rw [rate,abs_div,abs_of_pos hh,div_le_iff₀ hh,
    (increment H.sol.seg hr.1.le hrt.le ht.2 x).2,← Real.norm_eq_abs,← abs_of_pos hh]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hrt.le]
  intro z hz
  have he : z ∈ Icc s T := ⟨(hr.1.trans hz.1).le,hz.2.trans ht.2⟩
  rw [Real.norm_eq_abs]
  exact step_bd (H.hs.trans_le he.1) Q.lam.le (mul_nonneg (div_pos (Q.W_pos _) H.hs).le H.hd)
    (H.sol.seg.source z he) (H.source he) hz.2 (by linarith [hz.1]) x

lemma change_limit (hr : r ∈ Ioo s T) :
    Approach (𝓝[>] r) (changeRate u r) (sourceRate a r (state u r)) := by
  have hp := H.hs.trans hr.1
  let B := StableHeat.W a 0/s*D*(2^Lambda a*√(3/2))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (div_pos (Q.W_pos _) H.hs).le H.hd) (by positivity)
  refine ⟨?_,⟨_,envelope_mem.const_mul (B*r^(-Lambda a)),?_⟩,H.rate_limit hr⟩
  · filter_upwards [nearby hr hp] with t ht
    rw [rate_eq]
    exact (renorm_meas (((H.meas ht.1).sub (P_meas (H.meas
      (Ioo_subset_Icc_self hr)) _)).div_const _) _).aestronglyMeasurable
  · filter_upwards [nearby hr hp] with t ht x
    rw [rate_eq]
    refine (renorm_bound (hp.trans ht.2.1) (H.rate_bd hr ht.1 ht.2.1 ht.2.2) x).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hp ht.2.1.le (neg_nonpos.mpr Q.lam.le)) hB) (envelope_nn _)

end Family

end StableHeat.Gap

