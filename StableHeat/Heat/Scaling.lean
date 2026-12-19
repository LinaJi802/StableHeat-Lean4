import StableHeat.Heat.Solve

/-! Parabolic scaling for point-source solutions. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Filter Topology

variable {a L d t : ℝ} {u : SpaceTime}

lemma p_mul (ha : 1 < a) : p a * (a-1) = 1 := by
  rw [p,div_mul_cancel₀ _ (sub_pos.mpr ha).ne']

lemma scale_pow (ha : 1 < a) (hd : 0 < d) :
    (d ^ p a) ^ a = d ^ p a * d := by
  rw [← rpow_mul hd.le,show p a*a = p a+1 by linarith [p_mul ha],rpow_add_one hd.ne']

lemma scale_point (a L : ℝ) (hd : 0 < d) (t x) :
    d ^ p a * point L (d*t) (√d*x) = point (L*d^γ a) t x := by
  rw [point,point,K_rescale hd.le,γ,rpow_sub hd,sqrt_eq_rpow]
  ring

def rescale (a d : ℝ) (u : SpaceTime) (t x : ℝ) := d ^ p a * u (d*t) (√d*x)

lemma scale_integrand (ha : 1 < a) (hd : 0 < d) (hu : ∀ t > 0, ∀ x, 0 ≤ u t x)
    {s : ℝ} (hs : 0 < s) (t x) :
    P (t-s) (fun y => rescale a d u s y ^ a) x =
      (d ^ p a * d) * P (d*t-d*s) (fun y => u (d*s) y ^ a) (√d*x) := by
  have e : (fun y => rescale a d u s y ^ a) =
      fun y => (d ^ p a*d) * (u (d*s) (√d*y) ^ a) := by
    ext y
    rw [rescale,Real.mul_rpow (by positivity) (hu _ (mul_pos hd hs) _),scale_pow ha hd]
  rw [e,P_scale,P_scale_space (fun y => u (d*s) y ^ a) hd.le,mul_sub]

theorem Mild.rescale_point (hu : Mild a (point L) u) (ha : 1 < a) (hd : 0 < d) :
    Mild a (point (L * d ^ γ a)) (rescale a d u) := by
  refine Mild.of_standard a (measurable_const.mul (hu.meas.comp (show Measurable
    (fun z : ℝ × ℝ => (d*z.1,√d*z.2)) from by fun_prop))) ?_ ?_
  · exact fun _ ht _ => mul_nonneg (by positivity) (hu.nn _ (mul_pos hd ht) _)
  intro t ht x
  let f (s) := P (d*t-s) (fun y => u s y ^ a) (√d*x)
  rw [rescale,hu.standard (mul_pos hd ht),mul_sub,scale_point a L hd,
    ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le (mul_pos hd ht).le]
  have eq : d * (∫ s in 0..t, f (d*s)) = ∫ s in (0:ℝ)..d*t, f s := by
    simpa only [smul_eq_mul,mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t) f d
  change _ - d ^ p a * (∫ s in (0:ℝ)..d*t, f s) = _
  rw [← eq,← mul_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  exact interval_congr_pos ht (fun s hs => (scale_integrand ha hd hu.nn hs.1 t x).symm)

theorem scaling (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hd : 0 < d)
    (ht : 0 < t) (x) :
    pointV a (L*d^γ a) t x = d^p a * pointV a L (d*t) (√d*x) := by
  have h := mul_nonneg hL (rpow_nonneg hd.le (γ a))
  exact congrFun (unique ha (Free.of_point h) (point_mild ha h)
    ((point_mild ha hL).rescale_point ha.1 hd) ht) x

/-- Equation (eq:scal) in the manuscript. -/
theorem point_scaling (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (x) :
    pointV a L t x = t ^ (-p a) * pointV a (L*t^γ a) 1 (x/√t) := by
  rw [scaling ha hL ht zero_lt_one,mul_one,mul_div_cancel₀ _ (sqrt_pos_of_pos ht).ne',
    rpow_neg ht.le,inv_mul_cancel_left₀ (rpow_pos_of_pos ht _).ne']

theorem point_mono (ha : a ∈ Ioo (1:ℝ) 2) {M : ℝ} (hL : 0 ≤ L) (hle : L ≤ M)
    (ht : 0 < t) (x) : pointV a L t x ≤ pointV a M t x := by
  have hM := hL.trans hle
  exact monotone ha (Free.of_point hL) (Free.of_point hM) (point_mild ha hL) (point_mild ha hM)
    (fun _ hs y => mul_le_mul_of_nonneg_right hle (K_pos hs y).le) ht x

end StableHeat.Heat
