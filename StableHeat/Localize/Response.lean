import StableHeat.Localize.Test

/-! Increment and potential localization for arbitrary nonnegative backgrounds. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


variable {R m : ℝ}

namespace Model
variable (M : Model a)
include M in
lemma base_rate (hε : 0 < ε) (hs : 0 < s) (T) : RateOn s T (base a ε) := by
  have hl := (pulse_pos a hε).le
  obtain ⟨C,hC,h⟩ := (M.rate hs T).bound
  exact ⟨fun _ hr y => mul_nonneg (zero_lt_one.trans M.ha.1).le (rpow_nonneg
    ((point_mild M.ha hl).nn _ (hs.trans_le hr.1) _) _),
    C,hC,fun _ hr y => (base_le M.ha hl (hs.trans_le hr.1) y).trans (h _ hr y)⟩

include M in
lemma sub_base (hε : 0 < ε) (hs : 0 < s) (hst : s ≤ t)
    (hm : pulse a ε ≤ m) (hf : Data f) (hg : Data g) :
    Sub s t (base a ε) (fun r y => Y a m (fun z => f z+g z) r y - Y a m f r y) := by
  have hl := (pulse_pos a hε).le
  have H : Input a m f := ⟨M.ha,hl.trans hm,hf⟩
  refine ⟨_,(H.add_killed hg hs hst).seg,?_⟩
  intro r hr y
  have hp := hs.trans_le hr.1
  have he := (H.add_bounds hg hp y).1
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr he)
  refine le_trans ?_ (slope_bounds M.ha (H.nn hp y) he).1
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow ((point_mild M.ha hl).nn _ hp y)
    ((point_mono M.ha hl hm hp y).trans (H.dominates hp y))
    (sub_nonneg.mpr M.ha.1.le)) (zero_lt_one.trans M.ha.1).le

def responseC (R) := max 1 M.pay * stretch a R
lemma response_pos (hR : 1 ≤ R) : 0 < M.responseC R :=
  mul_pos (lt_max_of_lt_left zero_lt_one) (stretch_pos a (zero_lt_one.trans_le hR))

lemma response (hε : 0 < ε) (hh : ε ≤ h) (hm : pulse a ε ≤ m) (hf : Data f)
    (J : Local a R L h g) (ht : 0 < t) (x) :
    Y a m (fun y => f y+g y) t x - Y a m f t x ≤
      M.responseC R * L * h^ρ a (Lambda a) * amp (Lambda a) t := by
  have H : Input a m f := ⟨M.ha,(pulse_pos a hε).le.trans hm,hf⟩
  have hp := J.hh
  have hR := J.hR'
  have hL := J.hL
  have hj := stretch_pos a hR
  have he := (H.add_bounds J.hg ht x).2
  have hs := mul_pos hR hp
  rcases le_total t (R*h) with h₁|h₁
  · apply (he.trans (J.warm t x)).trans
    rw [stretch_eq a hR hp]
    have hu : amp (Lambda a) (R*h) ≤ amp (Lambda a) t :=
      rpow_le_rpow_of_nonpos ht h₁ (by linarith [M.lam])
    have hC : stretch a R ≤ M.responseC R :=
      le_mul_of_one_le_left hj.le (le_max_left _ _)
    rw [show L*(stretch a R*h^ρ a (Lambda a)*amp (Lambda a) (R*h)) =
      stretch a R*L*h^ρ a (Lambda a)*amp (Lambda a) (R*h) by ring]
    have ha := amp_pos (Lambda a) hs
    have hc := M.response_pos J.hR
    gcongr
  · have hε' := hh.trans (le_mul_of_one_le_left hp.le J.hR)
    have hb := M.propagate hε hε' h₁ (M.base_rate hε hs t) (fun _ _ _ => le_rfl)
      (M.sub_base hε hs h₁ hm hf J.hg)
      (show 0 ≤ stretch a R*L*h^ρ a (Lambda a) by positivity)
      (fun y => (H.add_bounds J.hg hs y).2.trans (J.spread y)) x
    have hu := M.pay_pos
    apply hb.trans
    rw [← mul_assoc,← mul_assoc]
    unfold responseC
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hj.le) hL) (by positivity))
      (bell_le _ (by norm_num) ht _) (bell_pos _ _ ht _).le (by positivity)

def lateC (R) := a * (M.responseC R)^(a-1)

lemma late_pos (hR : 1 ≤ R) : 0 < M.lateC R :=
  mul_pos (zero_lt_one.trans M.ha.1) (rpow_pos_of_pos (M.response_pos hR) _)

lemma late (H : Hit a ε δ) (hh : ε ≤ h) (hf : Data f) (J : Local a R L h g)
    (ht : 0 < t) (x) :
    hazard a ε δ (fun y => f y + g y) t x - hazard a ε δ f t x ≤
      M.lateC R * L^(a-1) * (h/t)^θ a / t := by
  have he {m} (hm : pulse a ε ≤ m) := M.response H.small.1 hh hm hf J ht x
  have h₁ := H.inputF hf
  have h₂ := h₁.bump H.pos.le
  refine (slope_cost M.ha (h₁.nn ht x) (h₂.nn ht x)
    (h₁.add_bounds J.hg ht x).1 (h₂.add_bounds J.hg ht x).1
    (he le_rfl) (he (le_add_of_nonneg_right H.pos.le))).trans (le_of_eq ?_)
  have hC := M.response_pos J.hR
  have hL := J.hL
  have hp := J.hh
  have hρ : -(Lambda a+1/2)*(a-1) = -θ a - 1 := by
    unfold θ ρ; linear_combination -p_mul M.ha.1
  rw [amp,mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),
    mul_rpow hC.le hL,← rpow_mul hp.le,← rpow_mul ht.le,hρ,
    show ρ a (Lambda a)*(a-1) = θ a by unfold θ; ring,rpow_sub ht,rpow_one,rpow_neg ht.le,
    div_rpow hp.le ht.le,lateC]
  ring

end Model

lemma early (H : Hit a ε δ) (hf : Data f) (J : Local a R L h g)
    (ht : 0 < t) (x) :
    hazard a ε δ (fun y => f y + g y) t x - hazard a ε δ f t x ≤ a*L^(a-1)/h := by
  refine ((H.inputF hf).rates_add J.hg H.pos.le ht x).2.trans ?_
  have hb := rpow_le_rpow (P_nonneg J.hg.nn t x) (J.warm t x) (sub_nonneg.mpr H.ha.1.le)
  rw [mul_comm L,factor_power H.ha.1 J.hh J.hL] at hb
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (zero_lt_one.trans H.ha.1).le

end StableHeat.Mix
