import StableHeat.Wake.Departure

/-! The free heat bound for the broad observation, at its own scale and after smoothing. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}

open Mix
variable {U V₁ W₁ : SpaceTime}


def halo (d x : ℝ) := exp (-(x^2/d))

lemma halo_pos (d x) : 0 < halo d x := exp_pos _
lemma halo_le (hd : 0 < d) (x) : halo d x ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
lemma halo_bb (hd : 0 < d) : BB (halo d) :=
  BB.of_nonneg (by unfold halo; fun_prop) (fun _ => (halo_pos _ _).le) (halo_le hd)
lemma halo_mono (hd : 0 < d) (he : d ≤ D) (x) : halo d x ≤ halo D x :=
  exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) hd he))

lemma halo_repr (hd : 0 < d) (x) :
    halo d x = √(d/2)/Form.Z * K (d/2) x := by
  rw [halo,K,show 2*(d/2) = d by ring,neg_div,← mul_assoc]
  have hz := Form.Z_pos
  field_simp

lemma heat_halo (hd : 0 < d) (ht : 0 ≤ t) (x) :
    Heat.P t (halo d) x ≤ halo (d+2*t) x := by
  have hp := P_K ht (show 0 < d/2 by positivity) x 0
  simp only [sub_zero] at hp
  have hh : 0 < d+2*t := by positivity
  rw [funext (halo_repr hd),P_scale,hp,halo_repr hh,show (d+2*t)/2 = t+d/2 by ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sqrt_le_sqrt (by linarith)) Form.Z_pos.le)
      (K_pos (by positivity) _).le

lemma via_halo (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hd : 0 < d)
    (hc : 0 ≤ C) (he : ∀ y, f y ≤ C * halo d y) (ht : 0 ≤ t) (x) :
    functionV a f t x ≤ C*halo (d+2*t) x := by
  refine (hf.le ha t x).trans ((P_mono hf.toBB ((halo_bb hd).scale C) he t x).trans ?_)
  rw [P_scale]
  exact mul_le_mul_of_nonneg_left (heat_halo hd ht x) hc

lemma cloud_center (hh : 0 < h) (y) : cloud h 0 y = halo (width*h) y := by
  rw [cloud,halo,sub_zero,div_pow,sq_sqrt (mul_pos width_pos hh).le]

lemma Pilot.initial (U : Pilot a C n) (hh : 0 < h) (y) :
    terminal a n h 0 y ≤ 2*demand a n h * halo (width*h) y := by
  rw [terminal,observation,cloud_center hh,two_mul,add_mul]
  apply add_le_add _ le_rfl
  rw [infiniteTest,sub_zero,demand,mul_comm (exp _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((U.upper _).trans ?_) (by positivity)
  refine mul_le_mul (exp_le_exp.mpr (by linarith [U.tickPositive])) ?_
    (exp_pos _).le (exp_pos _).le
  rw [halo,exp_le_exp,div_pow,sq_sqrt hh.le,show -(3/8)*(y^2/h) = -(y^2/(8/3*h)) by ring,
    neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num [width]) hh.le)

end StableHeat.Growth
