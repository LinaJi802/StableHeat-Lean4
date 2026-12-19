import StableHeat.End.Optimize

/-! Ordered limits. First compare at a fixed positive smoothing time,
then take the initial time to zero. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Heat Bands Jump
variable {a h T τ : ℝ} {μ : State} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

lemma terminal (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (hτ : 0 < τ)
    (ht : τ ≤ T) (hh : h ∈ Ioc (0:ℝ) 1) :
    distance T P X Y T h ≤ price₀ a T * unit₀ a τ μ := by
  refine sub_nonpos.mp (Tune.barrier hx hy ha hτ ht hl hh.1 (w := size T) ?_)
  intro q r hr
  have hs := hτ.le.trans ht
  have hu := (distance_contract hx hy hs hr.1 hr.2 (T := T) (by linarith [hh.2])).trans
    (compare q hx hy hs hr.1 (T := T) (by linarith [hh.2,hr.2])).2
  have hv : τ+r ≤ T+1 := add_le_add ht (hr.2.trans hh.2)
  have hw := (compare q hx hy hτ.le hr.1 hv).1.trans (early hx hy ha hτ hr.1 hv)
  unfold deltaF
  linarith only [hu,hw]

theorem vanishing (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (ht : 0 < T)
    (hh : h ∈ Ioc (0:ℝ) 1) : distance T P X Y T h = 0 := by
  have he : Tendsto (fun t : ℝ => t^drain a) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (drain_pos ha)
  have hi := he.const_mul (mass μ)
  rw [mul_zero] at hi
  have hv := (hi.rpow_const_nhds_zero (one_div_pos.mpr (zero_lt_one.trans ha.1))).const_mul (price₀ a T)
  rw [mul_zero] at hv
  exact le_antisymm (ge_of_tendsto hv ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht)).mono fun _ hτ =>
    terminal hx hy ha hl hτ.1 hτ.2 hh)) (distance_nn _ _ _ _ _ _)

lemma vanishing_profiles (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (ht : 0 < T)
    (hh : h ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ᵐ x, M h x (X T ω) = M h x (Y T ω) := by
  have hv := (integral_eq_zero_iff_of_nonneg (normAt_nn T X Y T h)
    (distance_budget T hx hy ht.le hh.1).int).mp (vanishing hx hy ha hl ht hh)
  filter_upwards [hv] with ω he
  let f := fun x => |M h x (X T ω)-M h x (Y T ω)|
  have hu : (∫ x, omega T (T+h) x * f x) = 0 := (weighted _ _ f).symm.trans he
  have hi := (weight_int T (T+h) f).mp (norm_budget T X Y T hh.1 ω).int
  have hk := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (omega_pos _ _ x).le (show 0 ≤ f x from abs_nonneg _)) hi).mp hu
  filter_upwards [hk] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (omega_pos _ _ _).ne'))

end StableHeat.Physical
