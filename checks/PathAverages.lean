import checks.ExplicitChange

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The two averages in Step 4 and Step 5. Only the initial bounds,
the small initial gap, and the hypothetical failure of the gain inequality
enter the sampling data. The stopped likelihood is constructed from the paths. -/

universe υ
open Quadratic

inductive PathAverages (a d C δ b M R L h : ℝ) : ℝ → ℝ → Prop
  | ofPair
    {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
    {μ η : State} {z : ℝ} {H : Twin N μ η X Y u u'}
    (q : Share H z) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w / z)) ∂shifted P X Y z) ≤ L) :
    PathAverages a d C δ b M R L h
      (bracketMean (changedLaw P X Y u u' μ η a z h (secondLog N X Y u u' h))
        ((observed X Y u u' a z h d C b δ (secondLog N X Y u u' h)).paid a b (period δ b) M) (ell h) (period δ b))
      (bracketMean (changedLaw P X Y u u' μ η a z h (secondLog N X Y u u' h))
        ((observed X Y u u' a z h d C b δ (secondLog N X Y u u' h)).kept a b (period δ b) M) (ell h) (period δ b))

variable {B K ρ σ M : ℝ}

theorem PathAverages.identified (hp : PathAverages.{υ} a d C δ b M R L h x y)
    (hd : Roof a D) (ht : Tests a d c B C K)
    (hδ : δ ∈ Ioo (0:ℝ) (1/4)) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ)
    (hw : Wide a h) (hs : scale a h ≤ h) :
    PaidValue.{υ} a d C ρ δ b M R L h x ∧ RetainedValue.{υ} a d C K ρ δ b M R L h y := by
  cases hp with
  | ofPair q hy hm hz hl =>
    obtain ⟨hI,hM,hP,hN⟩ := explicit_change (M := M) q hd hy hm hw hs hz ht hδ hb hr
    exact ⟨.ofPair q hy hm hz hl hI hM hP, .ofPair q hy hm hz hl hI hM hP hN⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.PathAverages.identified

