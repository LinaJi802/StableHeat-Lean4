import StableHeat.Balance.Primitive

/-! Lemma 2.13. The integrated identity holds for every terminal heat
time in (0,1]. The derivative statement follows almost everywhere. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a τ T h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

def deltaF (τ T : ℝ) (P : Measure Ω) (X Y : Path Ω) (h : ℝ) :=
  score q T P X Y T h - score q T P X Y τ h
def flux (τ T : ℝ) (P : Measure Ω) (a : ℝ) (u v : Density Ω) :=
  Balance.amount (priced q T P a u v) τ T

lemma setup (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) :
    Balance.Transport (score q T P X Y) (priced q T P a u v) (2*mass μ) :=
  ⟨fun _ hs _ hh => ⟨score_nn _ _ _ _ _ _ _,(score_budget q T hx hy hs hh).le⟩,
    fun _ hs => mscore q T hx hy hs,
    mpriced q T P a hx.predictable hy.predictable measurable_fst measurable_snd,
    fun _ _ hh => priced_nn q P a T hx.nonneg hy.nonneg _ hh,
    fun _ hs _ ht _ hh => transport q T hx hy ha hs ht hh⟩

lemma score_int (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hτ : 0 ≤ τ) :
    IntegrableOn (score q T P X Y τ) (Ioc 0 1) := by
  refine IntegrableOn.of_bound (by finiteness) (mscore q T hx hy hτ).aestronglyMeasurable
    (2*mass μ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  rw [Real.norm_eq_abs,abs_of_nonneg (score_nn _ _ _ _ _ _ _)]
  exact (score_budget q T hx hy hτ hh.1).le

theorem increments (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) :
    Balance.Increment (deficit q τ T P X Y u v) (deltaF q τ T P X Y) (flux q τ T P a u v) := by
  have b := setup q T hx hy ha
  have hi := score_int q T hx hy hτ
  have hj := score_int q T hx hy (hτ.trans ht)
  refine ⟨fun _ hh => deficit_nn q hx hy hτ hh T,deficit_limit q hx hy hτ T,hj.sub hi,
    fun _ hh => integral_nonneg fun _ => b.pos _ _ hh,fun _ hx' =>
      (b.rectangle_int hτ ht hx'.1 hx'.2).integral_prod_right,?_⟩
  intro x y hx' hxy hy'
  have hm := Ioc_subset_Ioc hx'.le hy'
  have hu := score₀_time q hx hy hτ T
  have he := b.balance hτ ht hx' hxy
  unfold deficit deltaF flux
  rw [integral_sub hu (score_time q hx hy hτ ⟨hx'.trans_le hxy,hy'⟩ T),
    integral_sub hu (score_time q hx hy hτ ⟨hx',hxy.trans hy'⟩ T),
    integral_sub (hj.mono_set hm) (hi.mono_set hm)]
  linarith only [he]

theorem heat_identity (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) (hh : h ∈ Ioc (0:ℝ) 1) :
    deficit q τ T P X Y u v h + (∫ r in Ioc 0 h, deltaF q τ T P X Y r) =
      ∫ r in Ioc 0 h, flux q τ T P a u v r :=
  (increments q hx hy ha hτ ht).primitive hh

theorem physical (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) :
    Tendsto (deficit q τ T P X Y u v) (𝓝[>] 0) (𝓝 0) ∧
    (∀ h ∈ Ioc (0:ℝ) 1, 0 ≤ deficit q τ T P X Y u v h) ∧
    IntegrableOn (flux q τ T P a u v) (Ioc 0 1) ∧
    ∀ᵐ h ∂volume.restrict (Ioc (0:ℝ) 1),
      HasDerivAt (deficit q τ T P X Y u v) (flux q τ T P a u v h - deltaF q τ T P X Y h) h ∧
      score q T P X Y T h - score q T P X Y τ h =
        -deriv (deficit q τ T P X Y u v) h + flux q τ T P a u v h := by
  have b := increments q hx hy ha hτ ht
  refine ⟨b.limit,b.pos,b.full,b.derivative.mono fun h hh => ⟨hh,?_⟩⟩
  rw [hh.deriv,deltaF]; ring

end StableHeat.Physical
