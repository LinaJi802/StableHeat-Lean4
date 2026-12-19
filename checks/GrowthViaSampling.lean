import checks.LastContradiction

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The gain inequality of Lemma 4.1 via Steps 1–5. This statement
makes explicit the availability of the four stopped stochastic
identities. It does not require a simultaneous choice across h or b.
The separate, unconditional theorem Growth.one_interval uses other
exponential tests and is independent of these inputs. -/
universe υ

def CanChange {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (u u' : Density Ω)
    (μ η : State) (a z h d C K ρ δ b M : ℝ) : Prop :=
  ∃ Z : (ℝ × ℝ) × Ω → ℝ → ℝ,
    let H₁ := changedLaw P X Y u u' μ η a z h Z
    let Q₂ := observed X Y u u' a z h d C b δ Z
    TiltInput P ℱ X Y u u' μ η a z h Z ∧
    DriftInput H₁ X Y u u' a z h d C Z ∧
    ProductInput H₁ Q₂ a ρ b (ell h) (period δ b) M ∧
    MomentInput H₁ Q₂ (piSpeed X Y u u' a h C) (ell h) (K+ratioConstant a) (period δ b) M

variable {B K ρ σ : ℝ}

theorem interval_via_sampling (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hδ : 0 < δ)
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ)
    (hgap : 8/9 < (1-8*δ)/p a) :
    let M := cutoffSize (averageConstant a R D d c B C K)
    ∀ᶠ b in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u u' : Density Ω}
        {z : ℝ} {H : Twin N μ η X Y u u'},
        Share H z → z ≤ exp (-(nSteps h : ℝ)) → eval η (window (1/32) 1 0) ≤ R → second μ η z R →
        CanChange P ℱ X Y u u' μ η a z h d C K ρ δ b M →
        IsProbabilityMeasure (shifted P X Y z) ∧
        Integrable (fun w => min ((nSteps h:ℝ)+1) (log (capital X Y 1 w/z))) (shifted P X Y z) ∧
        L < ∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w/z)) ∂shifted P X Y z := by
  dsimp only
  filter_upwards [no_small_scales.{υ} ha hp hδ hd hc ht hr R L hgap] with b hb
  filter_upwards [hb] with h hv
  intro Ω m P hP ℱ N μ η X Y u u' z H q hz hy hm h₀
  obtain ⟨Z,hI,hM,hA,hB⟩ := h₀
  refine ⟨q.prob,(q.paid_int (by positivity : 0 ≤ (nSteps h:ℝ)+1)).2.2,?_⟩
  by_contra! hl
  exact hv _ (.ofPair q hy hm hz hl hI hM hA hB)

theorem parameters (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (R L : ℝ) :
    ∃ ε D d c B C K δ ρ σ : ℝ,
      Envelope a ε ∧ Roof a D ∧ Tests a d c B C K ∧ δ ∈ Ioo (0:ℝ) (1/4) ∧
      8/9 < (1-8*δ)/p a ∧ WeightBounds a δ ρ σ ∧
      let M := cutoffSize (averageConstant a R D d c B C K)
      ∀ᶠ b in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u u' : Density Ω}
        {z : ℝ} {H : Twin N μ η X Y u u'},
        Share H z → z ≤ exp (-(nSteps h : ℝ)) → eval η (window (1/32) 1 0) ≤ R → second μ η z R →
        CanChange P ℱ X Y u u' μ η a z h d C K ρ δ b M →
        IsProbabilityMeasure (shifted P X Y z) ∧
        Integrable (fun w => min ((nSteps h:ℝ)+1) (log (capital X Y 1 w/z))) (shifted P X Y z) ∧
        L < ∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w/z)) ∂shifted P X Y z := by
  obtain ⟨ε,he,he'⟩ := Both.F_upper ha
  obtain ⟨D,hd⟩ := roof ha
  obtain ⟨d,c,B,C,K,ht⟩ := choose_tests ha hp
  obtain ⟨δ,hδ,hgap⟩ := choose_delta ha hp
  obtain ⟨ρ,σ,hr⟩ := weight_bounds ha hδ
  exact ⟨ε,D,d,c,B,C,K,δ,ρ,σ,⟨he,he'⟩,hd,ht,hδ,hgap,hr,
    interval_via_sampling ha hp hδ.1 hd ⟨he,he'⟩ ht hr R L hgap⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.CanChange
#print axioms StableHeat.Growth.Sampling.interval_via_sampling
#print axioms StableHeat.Growth.Sampling.parameters

