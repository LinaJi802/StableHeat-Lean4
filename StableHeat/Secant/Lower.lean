import StableHeat.Secant.Fields

/-! Initial trace and multiplicative comparison for all positive secants. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


def change (a L δ : ℝ) (f : ℝ → ℝ) (r y : ℝ) :=
  δ⁻¹ * (reaction a (Y a (L+δ) f) r y - reaction a (Y a L f) r y)

namespace Input
variable (H : Input a L f)
include H

lemma change_eq (hd : 0 < δ) (ht : 0 < t) (x) :
    change a L δ f t x = -(θrate a L δ f t x * diff a L δ f t x) := by
  unfold change reaction θrate diff
  rw [mul_left_comm (slope _ _ _) δ⁻¹,slope_id H.ha (H.nn ht x) (H.up hd.le ht x)]
  ring

lemma change_control (hd : 0 < δ) :
    ∃ c ≥ 0, Control (change a L δ f) K (k c) := by
  obtain ⟨c,hc,h⟩ := H.cap hd.le
  refine ⟨c,hc,⟨?_,?_⟩⟩
  · exact measurable_const.mul ((((H.bump hd.le).mild.meas.pow_const a).neg).sub
      ((H.mild.meas.pow_const a).neg))
  · intro r hr y
    have hb := H.diff_bounds hd hr y
    rw [H.change_eq hd hr,abs_neg,abs_of_nonneg (mul_nonneg (H.rate_nn hd.le hr _) hb.1)]
    exact mul_le_mul (h r hr y) hb.2 hb.1 ((k_rate hc).nn _ hr)

lemma evolves (hd : 0 < δ) : Evolves K (change a L δ f) (diff a L δ f) := by
  let B := H.bump hd.le
  obtain ⟨c,h₁,h₂⟩ := common_cap H.ha B.raw H.raw
  have hF := h₁.negative B.mild.within
  have hG := h₂.negative H.mild.within
  intro t ht x
  have he : J (change a L δ f) t x =
      δ⁻¹ * (J (reaction a (Y a (L+δ) f)) t x - J (reaction a (Y a L f)) t x) := by
    unfold J
    rw [← integral_sub (hF.back_integrable B.raw (k_rate h₁.pos) ht x)
      (hG.back_integrable H.raw (k_rate h₂.pos) ht x),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [back]
    unfold change
    rw [P_scale,P_sub (hF.bb B.raw hr.1) (hG.bb H.raw hr.1)]
    rfl
  rw [he,diff,B.mild.eqn t ht x,H.mild.eqn t ht x]
  unfold input
  field_simp
  ring

lemma lower (hd : 0 < δ) (ht : 0 < t) (hc : 0 ≤ C)
    (h : ∀ r ∈ Ioc 0 t, ∀ y, θrate a L δ f r y ≤ k C r) (x) :
    K t x ≤ E C t * diff a L δ f t x := by
  obtain ⟨c,hc',hF⟩ := H.change_control hd
  have he := (H.evolves hd).factor Free.kernel hF (k_rate hc') (E_factor hc) ht x
  rw [he,E_zero,one_mul,intervalIntegral.integral_of_le ht.le]
  apply le_add_of_nonneg_right
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hb := (H.killed hd hr.1 le_rfl).seg.bb r (by simp)
  have hh : 0 ≤ back (change a L δ f) t x r + k C r * back (diff a L δ f) t x r := by
    rw [back,back,← P_scale,← P_add (hF.bb Free.kernel hr.1) (hb.scale _)]
    apply P_nonneg
    intro y
    rw [H.change_eq hd hr.1]
    linarith only [mul_le_mul_of_nonneg_right (h _ hr y) (H.diff_bounds hd hr.1 y).1]
  rw [mul_assoc,← mul_add]
  exact mul_nonneg (E_pos _ _).le hh

lemma compare {g : ℝ → ℝ} (H' : Input a L g) (hd : 0 < δ) (ht : 0 < t)
    (h : ∀ s ∈ Ioc 0 t, Cost s t (θrate a L δ f) (θrate a L δ g) D) (x) :
    diff a L δ f t x ≤ exp D * diff a L δ g t x := by
  obtain ⟨c,hc,hb⟩ := H'.cap hd.le
  have he : Tendsto (fun s => exp D * (E c s * diff a L δ g t x))
      (𝓝[>] (0:ℝ)) (𝓝 (exp D * diff a L δ g t x)) := by
    simpa only [E_zero,one_mul] using!
      ((E_cont c).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul_const
        (diff a L δ g t x) |>.const_mul (exp D)
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs hs'
  have hp : 0 < s := hs
  have hst : s ≤ t := (show s < t from hs').le
  exact (H.killed hd hp hst).compare ((H'.killed hd hp hst).scale hp (E c s)) hp hst
    (H.rate hd.le hp _) (fun r hr y => mul_nonneg (E_pos _ _).le (H'.diff_bounds hd
      (hp.trans_le hr.1) y).1)
    (fun y => (H.diff_bounds hd hp y).2.trans
      (H'.lower hd hp hc (fun r hr => hb r hr.1) y)) (h _ ⟨hp,hst⟩) _

lemma decreasing (hg : Data g) (hd : 0 < δ) (ht : 0 < t) (x) :
    diff a L δ (fun y => f y + g y) t x ≤ diff a L δ f t x := by
  simpa using (H.plus hg).compare H hd ht (D := 0)
    (fun _ hs => Cost.of_le (fun _ hr y => (H.rates_add hg hd.le (hs.1.trans_le hr.1) y).1)) x

end Input
end StableHeat.Mix
