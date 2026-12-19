import checks.BoundedMean

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Right-hand sides of the estimates are actual time averages. The
probability space, noise, initial data and paths may vary at each h.
No a priori bound is imposed on the value of the average. -/

universe υ
inductive PaidValue (a d C ρ δ b M R L h : ℝ) : ℝ → Prop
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
      (observed X Y u u' a z h d C b δ Z) a ρ b (ell h) (period δ b) M) :
    PaidValue a d C ρ δ b M R L h
      (bracketMean (changedLaw P X Y u u' μ η a z h Z)
        ((observed X Y u u' a z h d C b δ Z).paid a b (period δ b) M) (ell h) (period δ b))

variable {B K ρ σ M : ℝ}

theorem PaidValue.bounds (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hδ : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ) (hcut : 0 < M)
    (hw : Wide a h) (hs : scale a h ≤ h) (hy : PaidValue.{υ} a d C ρ δ b M R L h y) :
    meanFloor a ρ b (period δ b) σ M (ell h) (stopError a ε D R L h)
      (averageConstant a R D d c B C K) ≤ y ∧ y ≤ 1 := by
  cases hy with
  | ofPair q h₁ hm hz hl hI hM hP =>
    exact ⟨finite_lower q hd h₁ hm hw hs hz ht hI hM hδ hb hr hcut hc hl hP,
      finite_upper q hd h₁ hm hw hs hz ht hI hM hδ hb hr hcut⟩

theorem paid_uniform (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hδ : 0 < δ)
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ) :
    let M := cutoffSize (averageConstant a R D d c B C K)
    ∃ κ > 0, ∀ᶠ b in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y,
      PaidValue.{υ} a d C ρ δ b M R L h y → κ * smallFactor a b ≤ y ∧ y ≤ 1 := by
  dsimp only
  obtain ⟨κ,hκ,h⟩ := glower_numeric ha hp hδ hr.rate σ (averageConstant a R D d c B C K) ε D R L
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h,eventually_gt_atTop (exp 1)] with b hv hb
  filter_upwards [hv,wide_eventually ha hp,gsmall ha] with h h₁ hw hs
  intro y hy
  obtain ⟨h₂,h₃⟩ := hy.bounds hd hc ht hδ hb hr (cutoff_pos _) hw hs.1
  exact ⟨h₁.le.trans h₂,h₃⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.PaidValue.bounds
#print axioms StableHeat.Growth.Sampling.paid_uniform

