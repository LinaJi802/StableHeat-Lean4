import checks.ComparisonOnInterval


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

theorem all_offsets (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 ≤ log b) (hc : 0 ≤ C)
    (hi : ∀ y, f y ≤ C*b*halo d y) :
    ∀ᶠ k in 𝓝[>] (0:ℝ),
      (∀ t, ContDiff ℝ 1 (offsetWall a (radius d b) k t)) ∧
      (∀ x, f x ≤ shield (1/2) (1/2) d (C*√(2*d)/b) 0 0 x +
        offsetWall a (radius d b) k 0 x) ∧
      ∀ t > 0, ∀ x, functionV a f t x ≤
        shield (1/2) (1/2) d (C*√(2*d)/b) 0 t x + offsetWall a (radius d b) k t x := by
  obtain ⟨D,hD⟩ := hf.bound
  have hp : 0 < max D 1 := lt_max_of_lt_right zero_lt_one
  have hC x := (le_abs_self _).trans ((hD x).trans (le_max_left D 1))
  filter_upwards [Ioc_mem_nhdsGT (advance_pos ha hp)] with k hk
  refine ⟨fun t => offsetWall_smooth (by unfold radius; positivity) _ _ _,
    fun x => ?_,fun t ht x => offset_bound ha hf hd hb hl hc hi hp hC hk ht x⟩
  rcases le_total |x| (radius d b) with hx|hx
  · exact le_add_of_nonneg_of_le (shield_nn (by positivity) (by positivity) _ _ _ _)
      ((hC x).trans (offsetWall_start ha hp hk hx))
  have hh := launch_tail hd (show (0:ℝ) ≤ 0 by rfl) (by positivity) hb hl hc hx
  rw [mul_zero,add_zero] at hh
  refine le_add_of_le_of_nonneg ((hi x).trans hh) ?_
  have hk' := hk.1
  have hw := wall_pos ha
  unfold offsetWall
  positivity

lemma offset_limit (ht : 0 < t) (a R x : ℝ) :
    Tendsto (fun k => offsetWall a R k t x) (𝓝[>] (0:ℝ))
      (𝓝 (wall a*t^(-p a)*exp (-(3/8)*(Metric.infDist x (Icc (-R) R))^2/t))) := by
  have hn : t + 0 ≠ 0 := by linarith
  have h : ContinuousAt (fun k => offsetWall a R k t x) 0 := by
    unfold offsetWall
    fun_prop (disch := positivity)
  simpa only [offsetWall,add_zero] using (h.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.all_offsets
#print axioms StableHeat.Growth.Sampling.offset_limit

