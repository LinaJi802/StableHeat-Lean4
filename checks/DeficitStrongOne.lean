import checks.JensenDominated

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

/-- Step 1 of Lemma 2.13. Dominated convergence in time and probability
uses the sum of masses from the first moment formula, after the two L¹
limits in space. -/
theorem deficit_L1 (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ) (T) :
    Tendsto (deficit q τ T P X Y u v) (𝓝[>] 0) (𝓝 0) := by
  have hi := (totals_int hx hy hτ T).const_mul 2
  have h : Tendsto (fun h => ∫ z, raw q T u v z - layer q T h u v z ∂band P τ T)
      (𝓝[>] 0) (𝓝 (∫ _z, (0:ℝ) ∂band P τ T)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
      exact ((raw_int q hx hy hτ T).sub (layer_int q hx hy hτ hh T)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
      filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hf hg hs
      exact fall_mass_two q hh.1 (add_le_add hs.2 hh.2) hf.slice hg.slice
    filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hf hg hs
    exact fall_L1 q hs.2 hf.slice hg.slice
  rw [integral_zero] at h
  apply h.congr'
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
  exact (deficit_eq q hx hy hτ hh T).symm

end StableHeat.Physical

#print axioms StableHeat.Physical.deficit_L1

