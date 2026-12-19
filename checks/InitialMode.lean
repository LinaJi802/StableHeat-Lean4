import checks.ConstantFloor
import checks.InitialPrice
import checks.Propagator

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open Form Shooting Mix
open scoped BoundedContinuousFunction
variable {a s t T x y z C D R c b ε : ℝ} {u v V : SpaceTime}
  {Q : Frame a} {F G : ℝ →ᵇ ℝ} {g : ℝ → ℝ}

lemma initial_one (a : ℝ) (hs : 0 < s) : Data (incoming a s 1) := by
  refine ⟨incoming_bb hs _ _, fun y => ?_⟩
  simpa [incoming] using (mul_pos (rpow_pos_of_pos hs (-Lambda a)) (K_pos hs y)).le

theorem normalized_dominates (Q : Frame a) (hs : 0 < s) (ht : s ≤ T)
    (hu : Killed s T (Mix.potential a) u) (he : u s = incoming a s 1) (z : ℝ) :
    Form.Z * exp (-(initialPrice a)) * gauged a u T z ≤ wScaled a s zero T z := by
  have H : Input a (pulse a s) zero := ⟨Q.ha,(pulse_pos a hs).le,data_zero⟩
  have hp := hs.trans_le ht
  have hh : exp (-(initialPrice a)) * u T (√T*z) ≤
      s^(-Lambda a) * B a (pulse a s) zero T (√T*z) := by
    refine (hu.scale hs _).bound_from_order ((H.B_killed hs ht).scale hs _) ht
      (Q.rate hs _) (fun _ hr x => mul_nonneg (rpow_nonneg hs.le _)
        (H.B_bounds (hs.trans_le hr.1) x).1) ?_ ?_ _
    · intro x
      rw [he,incoming,show (1 : ℝ →ᵇ ℝ) (x/√s) = 1 from rfl,mul_one,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (initial_comparison Q.ha hs x) (rpow_nonneg hs.le _)
    · intro r hr x
      rw [rateAt,Y_zero]
      exact base_le Q.ha H.hL (hs.trans_le hr.1) x
  rw [gaussian_coordinates hs hp,gauged,gauged,state,state,renorm,renorm]
  have hy := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (K_pos hp (√T*z)).le)
    (mul_nonneg Form.Z_pos.le (rpow_nonneg hp.le (Lambda a)))
  convert hy using 1 <;> ring

end StableHeat.Gap

#print axioms StableHeat.Gap.initial_one
#print axioms StableHeat.Gap.normalized_dominates

