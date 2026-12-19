import StableHeat.Weight.Interior

/-! The time-integrated deficit of Lemma 2.13, its Jensen representation
and the limit as the extra heat time tends down to zero. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a τ T h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

def score₀ (T : ℝ) (P : Measure Ω) (u v : Density Ω) (s : ℝ) :=
  ∫ ω, raw q T u v (s,ω) ∂P
def deficit (τ T : ℝ) (P : Measure Ω) (X Y : Path Ω) (u v : Density Ω) (h : ℝ) :=
  ∫ s in Ioc τ T, score₀ q T P u v s - score q T P X Y s h

lemma score_agrees (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ)
    (hh : 0 < h) (T) :
    (fun s => score q T P X Y s h) =ᵐ[volume.restrict (Ioc τ T)]
      fun s => ∫ ω, layer q T h u v (s,ω) ∂P := by
  filter_upwards [Measure.ae_ae_of_ae_prod (time_slices hx hτ T),
    Measure.ae_ae_of_ae_prod (time_slices hy hτ T),ae_restrict_mem measurableSet_Ioc] with s hu hv hs
  rw [(score_eq q T hx hy (hτ.trans hs.1.le) hh).2]
  apply integral_congr_ae
  filter_upwards [hu,hv] with ω hf hg
  change Represents (X s ω) (u s ω) at hf
  change Represents (Y s ω) (v s ω) at hg
  simp only [profile,initial,heat,M,hf.eval,hg.eval,layer,smooth,smoothed,value,D,A,av]

lemma score_time (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ)
    (hh : h ∈ Ioc (0:ℝ) 1) (T) : IntegrableOn (fun s => score q T P X Y s h) (Ioc τ T) :=
  (layer_int q hx hy hτ hh T).integral_prod_left.congr (score_agrees q hx hy hτ hh.1 T).symm

lemma score₀_time (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ) (T) :
    IntegrableOn (score₀ q T P u v) (Ioc τ T) :=
  (raw_int q hx hy hτ T).integral_prod_left

lemma deficit_eq (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ)
    (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    deficit q τ T P X Y u v h =
      ∫ z, (raw q T u v z - layer q T h u v z) ∂band P τ T := by
  have hi := raw_int q hx hy hτ T
  have hj := layer_int q hx hy hτ hh T
  rw [deficit,integral_sub (score₀_time q hx hy hτ T) (score_time q hx hy hτ hh T),
    integral_congr_ae (score_agrees q hx hy hτ hh.1 T),integral_sub hi hj,integral_prod _ hi,
    integral_prod _ hj]; rfl

theorem deficit_jensen (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ)
    (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    deficit q τ T P X Y u v h =
      ∫ w, spaceGap q T h u v w ∂zone spatialWeight P τ T := by
  have hi := spaceGap_int q hx hy hτ hh T
  rw [deficit_eq q hx hy hτ hh T,zone,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hu hv hs
  simp only [raw,layer,spaceGap,localDensity]
  exact (fall_eq q hh.1 (add_le_add hs.2 hh.2) hu.slice hv.slice).2.symm

theorem deficit_nn (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ)
    (hh : h ∈ Ioc (0:ℝ) 1) (T) : 0 ≤ deficit q τ T P X Y u v h := by
  rw [deficit_eq q hx hy hτ hh T]
  apply integral_nonneg_of_ae
  filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hu hv hs
  exact fall_nn q hh.1 (add_le_add hs.2 hh.2) hu.slice hv.slice

theorem deficit_limit (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ) (T) :
    Tendsto (deficit q τ T P X Y u v) (𝓝[>] 0) (𝓝 0) := by
  have hi := raw_int q hx hy hτ T
  have hu : Tendsto (fun h => ∫ z, layer q T h u v z ∂band P τ T)
      (𝓝[>] 0) (𝓝 (∫ z, raw q T u v z ∂band P τ T)) := by
    refine tendsto_integral_filter_of_dominated_convergence (raw q T u v) ?_ ?_ hi ?_
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
      exact (layer_int q hx hy hτ hh T).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
      filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hf hg hs
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ layer q T h u v z from smooth_nn _ _ _ _ _ _)]
      exact sub_nonneg.mp (fall_nn q hh.1 (add_le_add hs.2 hh.2) hf.slice hg.slice)
    · filter_upwards [time_slices hx hτ T,time_slices hy hτ T,band_time P τ T] with z hf hg hs
      exact smooth_limit q hs.2 hf.slice hg.slice
  have hw := (tendsto_const_nhds (x := ∫ z, raw q T u v z ∂band P τ T)).sub hu
  rw [sub_self] at hw
  refine hw.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
  rw [deficit_eq q hx hy hτ hh T,integral_sub hi (layer_int q hx hy hτ hh T)]

end StableHeat.Physical
