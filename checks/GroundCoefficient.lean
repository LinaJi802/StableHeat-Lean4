import checks.GaugedEndpoint
import checks.RankOne

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open Form Shooting Mix
open scoped BoundedContinuousFunction
variable {a s t T x y z C D R c b ε : ℝ} {u v V : SpaceTime}
  {Q : Frame a} {F G : ℝ →ᵇ ℝ} {g : ℝ → ℝ}

def unitFloor (Q : Frame a) := (√(normSq Q.G.ψ))⁻¹ * Q.B⁻¹
def overlap (Q : Frame a) := dot (fun _ => 1) Q.G.unit

lemma unitFloor_pos (Q : Frame a) : 0 < unitFloor Q :=
  mul_pos (inv_pos.mpr (sqrt_pos_of_pos Q.G.mass_pos)) (inv_pos.mpr Q.b_pos)

lemma unitFloor_le (Q : Frame a) (x : ℝ) : unitFloor Q ≤ Q.G.unit x := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sqrt_nonneg _))
  rw [inv_le_iff_one_le_mul₀ Q.b_pos]
  apply le_of_mul_le_mul_left _ (weight_pos x)
  rw [mul_one,← mul_assoc,mul_comm _ Q.B]
  exact Q.below x

lemma overlap_lower (Q : Frame a) : unitFloor Q ≤ overlap Q := by
  have hi := Q.G.unit_mem.f_mem.integrable (by norm_num)
  have hh := integral_mono (integrable_const (unitFloor Q)) hi (fun x => unitFloor_le Q x)
  simpa [overlap,dot] using hh

lemma projected_floor (Q : Frame a) (x : ℝ) :
    unitFloor Q ^ 2 ≤ overlap Q * Q.G.unit x := by
  rw [sq]
  exact mul_le_mul (overlap_lower Q) (unitFloor_le Q _) (unitFloor_pos Q).le
    ((unitFloor_pos Q).le.trans (overlap_lower Q))

def residualPath (Q : Frame a) (u : SpaceTime) :=
  shift Q u (overlap Q / (√(normSq Q.G.ψ)/Form.Z))

theorem residual_gauge (Q : Frame a) (u : SpaceTime) (ht : 0 < t) :
    gauged a (residualPath Q u) t = minus (gauged a u t) (overlap Q) Q.G.unit := by
  have hp := div_pos (sqrt_pos_of_pos Q.G.mass_pos) Form.Z_pos
  rw [residualPath,gauged_shift Q _ _ ht,div_mul_cancel₀ _ hp.ne']

end StableHeat.Gap

#print axioms StableHeat.Gap.unitFloor_pos
#print axioms StableHeat.Gap.unitFloor_le
#print axioms StableHeat.Gap.overlap_lower
#print axioms StableHeat.Gap.projected_floor
#print axioms StableHeat.Gap.residual_gauge

