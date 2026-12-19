import checks.TruncatedExpectation
import Mathlib.Probability.Martingale.OptionalSampling

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


/-- Round up to the next point of a finite mesh, fixing both endpoints. -/
def tick (n : ℕ) (t : ℝ) : ℝ := ⌈t * ((n:ℝ)+1)⌉₊ / ((n:ℝ)+1)

lemma tick_ge (n : ℕ) (t : ℝ) : t ≤ tick n t :=
  (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (Nat.le_ceil _)

lemma tick_le (n : ℕ) (ht : t ≤ 1) : tick n t ≤ 1 := by
  rw [tick,div_le_one (by positivity)]
  have hi : t*((n:ℝ)+1) ≤ ((n+1:ℕ):ℝ) := by
    rw [Nat.cast_add_one]
    exact mul_le_of_le_one_left (by positivity) ht
  simpa only [Nat.cast_add_one] using Nat.cast_le (α := ℝ) |>.mpr (Nat.ceil_le.mpr hi)

lemma tick_tendsto (ht : 0 ≤ t) : Tendsto (fun n => tick n t) atTop (𝓝[≥] t) := by
  have hu := (tendsto_const_nhds (x := t)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hu
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hu (fun n => tick_ge n t) (fun n => ?_),
    Eventually.of_forall fun n => tick_ge n t⟩
  have hn : 0 < (n:ℝ)+1 := by positivity
  change tick n t ≤ t + 1 / ((n:ℝ)+1)
  rw [tick,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg ht hn.le)).le

omit m in
lemma tick_range (n : ℕ) : (range (fun w => tick n (τ w))).Countable := by
  refine (countable_range (fun j : ℕ => (j:ℝ)/((n:ℝ)+1))).mono ?_
  rintro _ ⟨w,rfl⟩
  exact ⟨⌈τ w * ((n:ℝ)+1)⌉₊,rfl⟩

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.tick_ge
#print axioms StableHeat.Growth.SourceStop.tick_le
#print axioms StableHeat.Growth.SourceStop.tick_tendsto
#print axioms StableHeat.Growth.SourceStop.tick_range

