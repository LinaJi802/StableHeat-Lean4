import checks.ExteriorBound

/-! A Gaussian envelope of size A b at time zero has a small free tail
at time one. An exterior maximum argument handles each side separately. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def edge (d b : ℝ) := √(4*(d+2)*log b)

lemma edge_eq (hd : 0 < d) (hb : 1 ≤ log b) :
    edge d b ^ 2 = 4*(d+2)*log b := by
  have hu : 0 < log b := zero_lt_one.trans_le hb
  exact Real.sq_sqrt (by positivity)

lemma one_tail (hd : 0 < d) (hb : 0 < b) (hl : 1 ≤ log b) (hc : 0 ≤ C)
    (hx : edge d b ≤ |x|) :
    C*b*halo (d+2*1) x ≤ shield 0 (1/2) (d+2) (C/b) 0 1 x := by
  have hs := (sq_le_sq₀ (by unfold edge; positivity) (abs_nonneg x)).mpr hx
  rw [edge_eq hd hl,sq_abs] at hs
  rw [shield,neg_zero,rpow_zero,mul_one,sub_zero,halo,mul_one,
    show C*b=C/b*exp (2*log b) by rw [two_mul,exp_add,exp_log hb]; field_simp,mul_assoc,
    ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have hw : 2*log b ≤ (1/2)*(x^2/(d+2)) := by
    field_simp
    linarith
  have he := div_le_div_of_nonneg_left (sq_nonneg x) (by linarith : 0 < d+2)
    (by linarith : d+2 ≤ 1+(d+2))
  rw [mul_div_assoc]
  linarith only [hw,he]

theorem diffusion_wall (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hd : 0 < d) (hb : 0 < b) (hl : 1 ≤ log b) (hc : 0 ≤ C)
    (hi : ∀ y, f y ≤ C*b*halo d y) (ht : 1 ≤ t) (x : ℝ) :
    functionV a f t x ≤
      C/b*exp (-(x^2)/(2*(t+(d+2)))) +
      wall a*t^(-p a)*exp (-(3/8)*(max (|x|-edge d b) 0)^2/t) := by
  have he (y : ℝ) : edge d b ≤ |y| →
      functionV a f 1 y ≤ shield 0 (1/2) (d+2) (C/b) 0 1 y := fun h =>
    (via_halo ha hf hd (mul_nonneg hc hb.le) hi zero_le_one y).trans (one_tail hd hb hl hc h)
  have hv : shield 0 (1/2) (d+2) (C/b) 0 t x = C/b*exp (-(x^2)/(2*(t+(d+2)))) := by
    rw [shield,neg_zero,rpow_zero,mul_one,sub_zero]
    congr 2
    rw [← div_div,div_right_comm]
    ring
  rw [← hv]
  rcases le_total |x| (edge d b) with hx|hx
  · have hp := zero_lt_one.trans_le ht
    rw [max_eq_right (sub_nonpos.mpr hx)]
    norm_num
    apply le_add_of_nonneg_of_le (shield_nn (by positivity) (by positivity) _ _ _ _)
    exact (hf.universal ha hp _).trans
      (mul_le_mul_of_nonneg_right (wall_base ha) (rpow_pos_of_pos hp _).le)
  rw [max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total 0 x with hz|hz
  · rw [abs_of_nonneg hz] at hx ⊢
    have hu := exterior_diffusion ha hf (g := fun z => z - edge d b)
      (by fun_prop) zero_lt_one (show 0 < d+2 by positivity) (div_nonneg hc hb.le)
      (fun y hy => he y ((sub_nonneg.mp hy).trans (le_abs_self _)))
      (fun y hy => sub_eq_zero.mp hy) ht (sub_nonneg.mpr hx)
    simpa only [shield,add_zero] using hu
  rw [abs_of_nonpos hz] at hx ⊢
  have hu := exterior_diffusion ha hf (g := fun z => -z - edge d b)
    (R := -edge d b) (by fun_prop) zero_lt_one (show 0 < d+2 by positivity)
    (div_nonneg hc hb.le) (fun y hy => he y ((sub_nonneg.mp hy).trans (neg_le_abs _)))
    (fun y hy => by linarith only [hy]) ht (sub_nonneg.mpr hx)
  rw [show (-x-edge d b)^2=(x- -edge d b)^2 by ring]
  simpa only [shield,add_zero] using hu

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.diffusion_wall
