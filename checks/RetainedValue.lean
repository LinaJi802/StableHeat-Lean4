import checks.ActualRetention

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A value of the bracketed indicator of Bᵤ on an actual sample.
The same pair, law and noise are used in both bounds. -/

universe υ
inductive RetainedValue (a d C K ρ δ b M R L h : ℝ) : ℝ → Prop
  | ofPair
    {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
    {μ η : State} {z : ℝ} {H : Twin N μ η X Y u u'} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
    (q : Share H z) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w / z)) ∂shifted P X Y z) ≤ L)
    (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput (changedLaw P X Y u u' μ η a z h Z) X Y u u' a z h d C Z)
    (hP : ProductInput (changedLaw P X Y u u' μ η a z h Z)
      (observed X Y u u' a z h d C b δ Z) a ρ b (ell h) (period δ b) M)
    (hN : MomentInput (changedLaw P X Y u u' μ η a z h Z)
      (observed X Y u u' a z h d C b δ Z) (piSpeed X Y u u' a h C)
      (ell h) (K+ratioConstant a) (period δ b) M) :
    RetainedValue a d C K ρ δ b M R L h
      (bracketMean (changedLaw P X Y u u' μ η a z h Z)
        ((observed X Y u u' a z h d C b δ Z).kept a b (period δ b) M) (ell h) (period δ b))

variable {B K ρ σ M : ℝ}

theorem RetainedValue.bounds (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hδ : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ) (hcut : 0 < M)
    (hw : Wide a h) (hs : scale a h ≤ h) (hh : h ≤ log b/b)
    (hy : RetainedValue.{υ} a d C K ρ δ b M R L h y) :
    meanFloor a ρ b (period δ b) σ M (ell h) (stopError a ε D R L h)
      (averageConstant a R D d c B C K) ≤ y + tails a M (K+ratioConstant a) b ∧ y ≤ 1 ∧
      costConstant a * costScale a δ b * y ≤ 20 := by
  cases hy with
  | ofPair q h₁ hm hz hl hI hM hP hN =>
    obtain ⟨hu,hv⟩ := actual_retention q hd h₁ hm hw hs hz ht hI hM hδ hb hr hcut hN hh
    exact ⟨(finite_lower q hd h₁ hm hw hs hz ht hI hM hδ hb hr hcut hc hl hP).trans hu,hv⟩

theorem retained_uniform (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hδ : 0 < δ)
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ) :
    let M := cutoffSize (averageConstant a R D d c B C K)
    ∃ κ > 0, ∀ᶠ b in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y,
      RetainedValue.{υ} a d C K ρ δ b M R L h y →
        κ * smallFactor a b ≤ y ∧ y ≤ 1 ∧ costConstant a * costScale a δ b * y ≤ 20 := by
  dsimp only
  obtain ⟨κ,hκ,h⟩ := glower_numeric ha hp hδ hr.rate σ (averageConstant a R D d c B C K) ε D R L
  have hh := half_pos hκ
  refine ⟨κ/2,hh,?_⟩
  filter_upwards [h,eventually_gt_atTop (exp 1),
    tails_small ha hp (cutoffSize (averageConstant a R D d c B C K)) (K+ratioConstant a) hh]
    with b hv hb htail
  filter_upwards [hv,wide_eventually ha hp,gsmall ha,small_enough (large_b hb)] with h h₁ hw hs h₂
  intro y hy
  obtain ⟨h₃,h₄⟩ := hy.bounds hd hc ht hδ hb hr (cutoff_pos _) hw hs.1 h₂
  exact ⟨by linarith only [h₁,h₃,htail],h₄⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.RetainedValue.bounds
#print axioms StableHeat.Growth.Sampling.retained_uniform

