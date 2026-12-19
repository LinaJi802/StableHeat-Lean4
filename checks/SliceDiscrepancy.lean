import checks.ConfinedLoss
import checks.SpatialPair

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l u m : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}

def sliceError (X Y : Lone T) (t : ℝ) := ∫ x, |X (t,x) - Y (t,x)|

lemma slice_int (X Y : Lone T) : Integrable (sliceError X Y) (spanTime T) :=
  ((L1.integrable_coeFn X).sub (L1.integrable_coeFn Y)).abs.integral_prod_left

lemma slice_distance (X Y : Lone T) :
    ‖timePack T (sliceError X Y)‖ = dist X Y := by
  have h := ((L1.integrable_coeFn X).sub (L1.integrable_coeFn Y)).abs
  rw [L1.norm_eq_integral_norm,distance_formula,Loeb.delta]
  refine Eq.trans ?_ (integral_prod _ h).symm
  apply integral_congr_ae
  filter_upwards [timePack_coe (slice_int X Y)] with t ht
  rw [ht,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ sliceError X Y t from
    integral_nonneg fun _ => abs_nonneg _)]
  rfl

theorem slice_in_measure (h : Tendsto V atTop (𝓝 X)) :
    TendstoInMeasure (spanTime T) (fun n => sliceError (V n) X) atTop (fun _ => 0) := by
  have he : Tendsto (fun n => timePack T (sliceError (V n) X)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [slice_distance]
    exact tendsto_iff_dist_tendsto_zero.mp h
  exact ((tendstoInMeasure_of_tendsto_Lp he).congr_left
    (fun n => timePack_coe (slice_int (V n) X))).congr_right (Lp.coeFn_zero ..)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.slice_distance
#print axioms StableHeat.Selection.Randomized.slice_in_measure

