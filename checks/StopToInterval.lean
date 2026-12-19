import checks.FixedCostLimit
import checks.IntegerClock

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

theorem interval_by_stopping (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hδ : δ ∈ Ioo (0:ℝ) (1/4))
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
  obtain ⟨κ,hκ,h⟩ := fixed_cost_limit.{υ} ha hp hδ hd hc ht hr R L
  obtain ⟨b,hb,he⟩ := (h.and ((last_diverges hgap hκ).eventually
    (eventually_gt_atTop 20))).exists
  filter_upwards [hb] with h hh
  intro Ω m P hP ℱ N μ η X Y u u' z H q hz hy hm
  refine ⟨q.prob,(q.paid_int (by positivity : 0 ≤ (nSteps h:ℝ)+1)).2.2,?_⟩
  by_contra! hl
  exact he.not_ge (hh (.witness q hy hm hz hl))

theorem integer_gain (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (R L : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u u' : Density Ω}
        {z : ℝ} {H : Twin N μ η X Y u u'},
        Share H z → z ≤ exp (-(n:ℝ)) → eval η (window (1/32) 1 0) ≤ R → second μ η z R →
        IsProbabilityMeasure (shifted P X Y z) ∧
        Integrable (fun ω => min ((n:ℝ)+1) (log (capital X Y 1 ω/z))) (shifted P X Y z) ∧
        L < ∫ ω, min ((n:ℝ)+1) (log (capital X Y 1 ω/z)) ∂shifted P X Y z := by
  obtain ⟨ε,hε,hbound⟩ := Both.F_upper ha
  have he : Envelope a ε := ⟨hε,hbound⟩
  obtain ⟨D,hd⟩ := roof ha
  obtain ⟨d,c,B,C,K,ht⟩ := choose_tests ha hp
  obtain ⟨δ,hδ,hgap⟩ := choose_delta ha hp
  obtain ⟨ρ,σ,hr⟩ := weight_bounds ha hδ
  have hb := interval_by_stopping.{υ} ha hp hδ hd he ht hr R L hgap
  filter_upwards [depthScale_lim.eventually hb] with n hn
  rw [depth_steps] at hn
  exact hn

theorem one_interval_by_stopping (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (R L : ℝ) :
    ∃ K > 0, ∃ b > 0,
      ∀ {Ω : Type υ} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u u' : Density Ω}
        {z : ℝ} {H : Twin N μ η X Y u u'},
        Share H z → z ≤ b → eval η (window (1/32) 1 0) ≤ R → second μ η z R →
        IsProbabilityMeasure (shifted P X Y z) ∧
        Integrable (fun ω => min (K+1) (log (capital X Y 1 ω/z))) (shifted P X Y z) ∧
        L < ∫ ω, min (K+1) (log (capital X Y 1 ω/z)) ∂shifted P X Y z := by
  obtain ⟨n,hn,hk⟩ := ((integer_gain.{υ} ha hp R L).and (eventually_gt_atTop 0)).exists
  exact ⟨n,by exact_mod_cast hk,_,exp_pos _,hn⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.interval_by_stopping
#print axioms StableHeat.Growth.Sampling.integer_gain
#print axioms StableHeat.Growth.Sampling.one_interval_by_stopping


