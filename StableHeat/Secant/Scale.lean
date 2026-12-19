import StableHeat.Secant.Deficit

/-! Scale-independent Gaussian bounds at the initial scale and every later time. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


abbrev hazard (a ε δ : ℝ) (f : ℝ → ℝ) := θrate a (pulse a ε) δ f
def flow (a ε δ : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  ε^(-Lambda a) * diff a (pulse a ε) δ f t x

structure Hit (a ε δ : ℝ) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  small : ε ∈ Ioc (0:ℝ) 1
  pos : 0 < δ
  le : δ ≤ pulse a ε

def stepC (a : ℝ) := a*(2*Form.Z)^(a-1)
lemma stepC_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < stepC a :=
  mul_pos (zero_lt_one.trans ha.1) (rpow_pos_of_pos (mul_pos (by norm_num) Form.Z_pos) _)

namespace Hit
variable (H : Hit a ε δ)
include H

lemma inputF (hf : Data f) : Input a (pulse a ε) f := ⟨H.ha,(pulse_pos a H.small.1).le,hf⟩
lemma rate (hf : Data f) (hs : 0 < s) (t) : RateOn s t (hazard a ε δ f) :=
  (H.inputF hf).rate H.pos.le hs t
lemma killed (hf : Data f) (hs : 0 < s) (hst : s ≤ t) :
    Killed s t (hazard a ε δ f) (flow a ε δ f) :=
  ((H.inputF hf).killed H.pos hs hst).scale hs _
lemma nn (hf : Data f) (ht : 0 < t) (x) : 0 ≤ flow a ε δ f t x :=
  mul_nonneg (rpow_nonneg H.small.1.le _) ((H.inputF hf).diff_bounds H.pos ht x).1
lemma floor (hf : Data f) (ht : 0 < t) (x) : base a ε t x ≤ hazard a ε δ f t x :=
  floor_rate H.ha H.small.1 hf H.pos.le ht x
lemma ceil (ht : 0 < t) (x) : hazard a ε δ zero t x ≤ potential a t x :=
  ceiling_rate H.ha H.small.1 H.pos.le ht x
lemma mono (hf : Data f) (hg : Data g) (ht : 0 < t) (x) :
    flow a ε δ (fun y => f y + g y) t x ≤ flow a ε δ f t x :=
  mul_le_mul_of_nonneg_left ((H.inputF hf).decreasing hg H.pos ht x) (rpow_nonneg H.small.1.le _)
lemma le_zero (hf : Data f) (ht : 0 < t) (x) :
    flow a ε δ f t x ≤ flow a ε δ zero t x := by
  simpa only [zero,zero_add] using H.mono data_zero hf ht x

lemma initial_upper (hf : Data f) (x) :
    flow a ε δ f ε x ≤ Form.Z * bell (Lambda a) (1/2) ε x := by
  rw [← K_thin _ H.small.1]
  exact mul_le_mul_of_nonneg_left ((H.inputF hf).diff_bounds H.pos H.small.1 _).2
    (rpow_nonneg H.small.1.le _)

lemma step_bound (ht : t ∈ Ioc 0 ε) (x) :
    hazard a ε δ zero t x ≤ k (stepC a/√ε) t := by
  have hε := H.small.1
  have hc := H.inputF data_zero
  have hL := pulse_pos a hε
  have hy := (hc.bump H.pos.le).le ht.1 x
  rw [P_const,add_zero] at hy
  have hz := Form.Z_pos
  have ht' := sqrt_pos_of_pos ht.1
  have he := sqrt_pos_of_pos hε
  have h₁ : Y a (pulse a ε+δ) zero t x ≤ ε^(-p a)*(2*Form.Z*(√ε/√t)) := by
    have hp : pulse a ε = ε^(-p a)*√ε := by
      rw [pulse,γ,neg_sub,sub_eq_neg_add,rpow_add hε,← sqrt_eq_rpow]
    refine hy.trans ((mul_le_mul (show pulse a ε+δ ≤ 2*pulse a ε by linarith [H.le])
      (K_bound ht.1 x) (K_pos ht.1 x).le (by positivity)).trans (le_of_eq ?_))
    rw [hp]; ring
  refine (slope_bounds H.ha (hc.nn ht.1 x) (hc.up H.pos.le ht.1 x)).2.trans ?_
  have h₀ := (hc.bump H.pos.le).nn ht.1 x
  have hh := mul_le_mul_of_nonneg_left (rpow_le_rpow h₀ h₁ (sub_nonneg.mpr H.ha.1.le))
    (zero_lt_one.trans H.ha.1).le
  rw [factor_power H.ha.1 hε (by positivity),mul_rpow (by positivity) (by positivity)] at hh
  have hp := rpow_le_rpow_of_exponent_le (show 1 ≤ √ε/√t by
    exact (one_le_div ht').mpr (sqrt_le_sqrt ht.2)) (show a-1 ≤ 1 by linarith [H.ha.2])
  rw [rpow_one] at hp
  have hb := stepC_pos H.ha
  refine hh.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2*Form.Z)^(a-1))) hε.le)
    (zero_lt_one.trans H.ha.1).le).trans ?_)
  rw [k,size]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (div_pos hb he).le)
  unfold stepC
  apply le_of_eq
  field_simp
  rw [sq_sqrt hε.le]

lemma initial_lower (x) :
    Form.Z * bell (Lambda a) (1/2) ε x ≤ exp (3*stepC a) * flow a ε δ zero ε x := by
  have hε := H.small.1
  have hs := sqrt_pos_of_pos hε
  have hb := stepC_pos H.ha
  have hh := (H.inputF data_zero).lower H.pos hε (div_pos hb hs).le (fun _ hr => H.step_bound hr) x
  have he : E (stepC a/√ε) ε ≤ exp (3*stepC a) := by
    rw [E,exp_le_exp,div_mul_eq_mul_div,div_le_iff₀ hs]
    have hl : ε ≤ √ε := by nlinarith [sq_sqrt hε.le,sqrt_le_one.mpr H.small.2]
    linarith only [mul_le_mul_of_nonneg_left hl hb.le]
  rw [← K_thin _ hε,flow,mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right he
    ((H.inputF data_zero).diff_bounds H.pos hε _).1)) (rpow_nonneg hε.le _)

end Hit
end StableHeat.Mix
