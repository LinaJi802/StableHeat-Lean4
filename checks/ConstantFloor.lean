import checks.ShortCompactFloor

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open Form Shooting Mix
open scoped BoundedContinuousFunction
variable {a s t T x y z C D R c b ε : ℝ} {u v V : SpaceTime}
  {Q : Frame a} {F G : ℝ →ᵇ ℝ} {g : ℝ → ℝ}

/-- Uniform lower bound on compact sets for the gauged evolution from the
constant function one. The long-time argument extracts the leading mode. -/
theorem constant_floor (Q : Frame a) (R : ℝ) :
    ∃ c > 0, ∀ {s T : ℝ} {u : SpaceTime}, 0 < s → s ≤ T →
      Killed s T (Mix.potential a) u → u s = incoming a s 1 →
      ∀ z, |z| ≤ R → c ≤ gauged a u T z := by
  obtain ⟨η,hη,H⟩ := ground_long Q R
  have hp := unitFloor_pos Q
  refine ⟨min (unitFloor Q ^ 2 / 2) (exp (-(StableHeat.W a 0 * (exp 1 / η)))),
    lt_min (by positivity) (exp_pos _),?_⟩
  intro s T u hs ht hu he z hz
  rcases le_total (s/(T/exp 1)) η with h|h
  · exact (min_le_left _ _).trans (H hs ht h hu he z hz)
  apply (min_le_right _ _).trans (ground_short Q hs ht hu he _ z)
  have h₁ := (le_div_iff₀ (div_pos (hs.trans_le ht) (exp_pos 1))).mp h
  rw [← mul_div_assoc,div_le_iff₀ (exp_pos 1)] at h₁
  rw [div_le_div_iff₀ hs hη.1]
  simpa [mul_comm] using h₁

end StableHeat.Gap

#print axioms StableHeat.Gap.constant_floor

