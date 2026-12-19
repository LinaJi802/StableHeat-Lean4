import checks.VerifiedChange

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Closing the stopped identities before the final contradiction. This proof
works on each probability space, with all constants chosen independently
of the joint law. -/
universe υ
variable {B K ρ σ : ℝ}

theorem interval_from_paths (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hδ : δ ∈ Ioo (0:ℝ) (1/4))
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ)
    (hgap : 8/9 < (1-8*δ)/p a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u u' : Density Ω}
        {z : ℝ} {H : Twin N μ η X Y u u'},
        Share H z → z ≤ exp (-(nSteps h : ℝ)) → eval η (window (1/32) 1 0) ≤ R → second μ η z R →
        IsProbabilityMeasure (shifted P X Y z) ∧
        Integrable (fun w => min ((nSteps h:ℝ)+1) (log (capital X Y 1 w/z))) (shifted P X Y z) ∧
        L < ∫ w, min ((nSteps h:ℝ)+1) (log (capital X Y 1 w/z)) ∂shifted P X Y z := by
  obtain ⟨b,hu,hb⟩ := ((interval_via_sampling.{υ} ha hp hδ.1 hd hc ht hr R L hgap).and
    (eventually_gt_atTop (exp 1))).exists
  filter_upwards [hu,wide_eventually ha hp,gsmall ha] with h hv hw hs
  intro Ω m P hP ℱ N μ η X Y u u' z H q hz hy hm
  exact hv q hz hy hm (CanChange.verified q hd hy hm hw hs.1 hz ht hδ hb hr)

theorem one_interval_verified (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (R L : ℝ) :
    ∃ K > 0, ∃ b > 0,
      ∀ {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u u' : Density Ω}
        {z : ℝ} {H : Twin N μ η X Y u u'},
        Share H z → z ≤ b → eval η (window (1/32) 1 0) ≤ R → second μ η z R →
        IsProbabilityMeasure (shifted P X Y z) ∧
        Integrable (fun ω => min (K+1) (log (capital X Y 1 ω/z))) (shifted P X Y z) ∧
        L < ∫ ω, min (K+1) (log (capital X Y 1 ω/z)) ∂shifted P X Y z := by
  obtain ⟨ε,D,d,c,B,C,K,δ,ρ,σ,he,hd,ht,hδ,hgap,hr,_⟩ := parameters.{υ} ha hp R L
  have hb := interval_from_paths.{υ} ha hp hδ hd he ht hr R L hgap
  obtain ⟨h,hh,hw⟩ := (hb.and (wide_eventually ha hp)).exists
  have hk : 0 < (nSteps h:ℝ) := by linarith only [hw.parameters.1,hw.parameters.2]
  exact ⟨nSteps h,hk,_,exp_pos _,hh⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.interval_from_paths
#print axioms StableHeat.Growth.Sampling.one_interval_verified

