import checks.LastPower

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

/-- Failure at one scale allows the law, paths, and noise space to depend
on that scale. There is no assumption about a common realization. -/
inductive LowGrowth (a R L h : ℝ) : Prop
  | witness
    {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
    {μ η : State} {z : ℝ} {H : Twin N μ η X Y u u'}
    (q : Share H z) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w / z)) ∂shifted P X Y z) ≤ L)
    : LowGrowth a R L h

theorem fixed_cost_limit (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hδ : δ ∈ Ioo (0:ℝ) (1/4))
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ) :
    ∃ κ > 0, ∀ᶠ b in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ),
      LowGrowth.{υ} a R L h → κ * lastPower a δ b ≤ 20 := by
  let m := averageConstant a R D d c B C K
  obtain ⟨κ,hκ,h⟩ := glower_numeric ha hp hδ.1 hr.rate σ m ε D R L
  have hh := half_pos hκ
  refine ⟨costConstant a * (κ/2),mul_pos (cost_pos ha) hh,?_⟩
  filter_upwards [h,eventually_gt_atTop (exp 1),
    tails_small ha hp (cutoffSize m) (K+ratioConstant a) hh] with b hv hb htail
  filter_upwards [hv,wide_eventually ha hp,gsmall ha,small_enough (large_b hb)] with h h₁ hw hs h₂
  rintro ⟨q,hy,hm,hz,hl⟩
  obtain ⟨h₃,h₄⟩ := both_window_bounds q hd hy hm hw hs.1 hz ht hδ hb hr
    (cutoff_pos m) h₂ hc hl
  exact last_bound ha (large_b hb) (by linarith only [h₁,h₃,htail]) h₄

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.LowGrowth
#print axioms StableHeat.Growth.Sampling.fixed_cost_limit

