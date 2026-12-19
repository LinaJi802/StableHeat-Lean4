import checks.SamplingClimb

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j k : ℕ} {δ C c β ε : ℝ} {w : Ω}


universe w₀

theorem grid_gain_by_sampling (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hβ : p a < β) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∀ c > 0,
      ∃ z > 0, GridGain.{w₀} a β k L C c z := by
  have hm := mul_pos (sub_pos.mpr hβ) (log_pos (by norm_num : (1:ℝ) < 2))
  have hu₀ : 0 < 4 - p a * log 2 := by
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),one_lt_p ha]
  let δ := min (4-p a*log 2) ((β-p a)*log 2) / 7
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : 6*δ ≤ 4-p a*log 2 := by
    have hx : 7*δ ≤ 4-p a*log 2 := by unfold δ; linarith [min_le_left (4-p a*log 2) ((β-p a)*log 2)]
    linarith
  have hβ' : 6*δ ≤ (β-p a)*log 2 := by
    have hx : 7*δ ≤ (β-p a)*log 2 := by unfold δ; linarith [min_le_right (4-p a*log 2) ((β-p a)*log 2)]
    linarith
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < δ/12 by positivity))] with k hk hu hv
  have hk' : 0 < k := hk
  have hh := sub_pos.mpr ha.1
  have he := ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const
    (p := a-1) (.inr hh.le)).const_mul 2
  rw [zero_rpow hh.ne',mul_zero] at he
  filter_upwards [self_mem_nhdsWithin,he.eventually (gt_mem_nhds hk')] with L hL hl
  intro C _ c hc
  obtain ⟨b,d,hg⟩ := interval_rule ha hp (max (1/L) (4/δ)) 4
  refine ⟨floorMass b d δ (extraCount δ k C) c,exp_pos _,?_⟩
  intro Ω m P hP ℱ N μ η X Y u v J ξ m₀ H q₀ hx hi hb
  exact Restart.climb q₀ hg hd hδ hβ' hc hx hi (q₀.exceptional_count hx hd ⟨hk',le_of_lt hu⟩
    (by linarith only [show k < δ/12 from hv]) (show 0 < L from hL) (le_of_lt hl) hb)

end StableHeat.Restart

#print axioms StableHeat.Restart.grid_gain_by_sampling

