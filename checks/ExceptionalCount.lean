import checks.BadScales

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}

def extraCount (δ k C : ℝ) := 2*(C+cushion k)+δ/4*radiusAllowance

lemma Share.exceptional_count (W : Share H m₀) (hp : Pin μ η m₀ ξ)
    (hd : 0 < δ) (hk : k ∈ Ioc (0:ℝ) 1) (hk' : 12*k ≤ δ)
    (hL : 0 < L) (hl : 2*L^(a-1) ≤ k)
    (hb : ∀ n ≤ J, Mix.ledger a L ξ n η ≤ k*n+C) :
    Likely (shifted P X Y m₀) (2/50) (fun w => ∀ n ≤ J,
      ((exceptional X Y a ξ J n (max (1/L) (4/δ)) w).card : ℝ) ≤ δ*n+extraCount δ k C) := by
  let _ := W.prob
  have hu := W.budget_bg hk hL hl hb
  have hv := (W.pinned hp).radius_prefix J
  refine ((hu.and hv).weaken (by norm_num : (1:ℝ)/50+1/50 ≤ 2/50)).mono ?_
  intro w hw n hn
  apply (exceptional_le hL hd (le_max_left _ _) (le_max_right _ _) X Y a ξ J n w).trans
  refine (add_le_add (mul_le_mul_of_nonneg_left (hw.1 n hn) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hw.2 n hn) (show 0 ≤ δ/4 by positivity))).trans ?_
  unfold extraCount
  linarith only [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) n)]

universe z

/-- Formula (4.19), with the threshold and allowance chosen before the grid
length, the filtered probability space and the solutions. -/
theorem bad_scales (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∃ R > 0, ∃ D ≥ 0,
      ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
        {J : ℕ} {ξ m₀ : ℝ} {H : Twin N μ η X Y u v},
        Share H m₀ → Pin μ η m₀ ξ →
        (∀ n ≤ J, Mix.ledger a L ξ n η ≤ k*n+C) →
        1-2/50 ≤ (shifted P X Y m₀).real
          {w | ∀ n ≤ J, ((exceptional X Y a ξ J n R w).card : ℝ) ≤ δ*n+D} := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < δ/12 by positivity))] with k hk hu hv
  have hk' : 0 < k := hk
  have hh := sub_pos.mpr ha.1
  have he := ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const
    (p := a-1) (.inr hh.le)).const_mul 2
  rw [zero_rpow hh.ne',mul_zero] at he
  filter_upwards [self_mem_nhdsWithin,he.eventually (gt_mem_nhds hk')] with L hL hl
  intro C hC
  have hx : 0 < L := hL
  refine ⟨max (1/L) (4/δ),lt_of_lt_of_le (by positivity) (le_max_right _ _),
    extraCount δ k C,?_,?_⟩
  · have := radiusAllowance_nonneg
    have := cushion_nn hk'
    unfold extraCount
    positivity
  intro Ω m P hP ℱ N μ η X Y u v J ξ m₀ H W hp hb
  let _ := W.prob
  exact (W.exceptional_count hp hd ⟨hk',le_of_lt hu⟩
    (by linarith only [show k < δ/12 from hv]) hx (le_of_lt hl) hb).lower

end StableHeat.Growth

#print axioms StableHeat.Growth.Share.exceptional_count
#print axioms StableHeat.Growth.bad_scales

