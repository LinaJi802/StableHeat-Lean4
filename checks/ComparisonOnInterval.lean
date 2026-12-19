import checks.OffsetComparison
import checks.JoinedWall


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

theorem offset_bound {C₀ : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 ≤ log b) (hc : 0 ≤ C)
    (hi : ∀ y, f y ≤ C*b*halo d y)
    (h₀ : 0 < C₀) (hC : ∀ y, f y ≤ C₀) (hk : k ∈ Ioc 0 (advance a C₀))
    (ht : 0 < t) (x : ℝ) :
    functionV a f t x ≤
      shield (1/2) (1/2) d (C*√(2*d)/b) 0 t x +
      offsetWall a (radius d b) k t x := by
  let s := min t (d/4)
  have hs : 0 < s := lt_min ht (by positivity)
  have he (y : ℝ) : radius d b ≤ |y| →
      functionV a f s y ≤ shield (1/2) (1/2) d (C*√(2*d)/b) 0 s y := fun h =>
    (via_halo ha hf hd (mul_nonneg hc hb.le) hi hs.le y).trans
      (launch_tail hd hs.le (min_le_right _ _) hb hl hc h)
  rw [offsetWall,interval_distance (by unfold radius; positivity)]
  rcases le_total |x| (radius d b) with hx|hx
  · have hp := add_pos ht hk.1
    rw [max_eq_right (sub_nonpos.mpr hx)]
    norm_num
    apply le_add_of_nonneg_of_le (shield_nn (by positivity) (by positivity) _ _ _ _)
    exact ((hf.constant_bound ha h₀ hC ht x).trans (shifted_cap ha hk ht.le)).trans
      (mul_le_mul_of_nonneg_right (wall_base ha) (rpow_pos_of_pos hp _).le)
  rw [max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total 0 x with hz|hz
  · rw [abs_of_nonneg hz] at hx ⊢
    have hu := shifted_exterior ha hf (g := fun z => z - radius d b)
      (by fun_prop) hs hd (by positivity) h₀ hC hk
      (fun y hy => he y ((sub_nonneg.mp hy).trans (le_abs_self _)))
      (fun y hy => sub_eq_zero.mp hy) (min_le_left _ _) (sub_nonneg.mpr hx)
    simpa only [shield] using hu
  rw [abs_of_nonpos hz] at hx ⊢
  have hu := shifted_exterior ha hf (g := fun z => -z - radius d b)
    (R := -radius d b) (by fun_prop) hs hd (by positivity) h₀ hC hk (fun y hy => he y ((sub_nonneg.mp hy).trans (neg_le_abs _)))
    (fun y hy => by linarith only [hy]) (min_le_left _ _) (sub_nonneg.mpr hx)
  rw [show (-x-radius d b)^2=(x- -radius d b)^2 by ring]
  simpa only [shield] using hu

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.offset_bound

