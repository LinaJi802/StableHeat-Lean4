import checks.StopMeasurable

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "S₁" => record X Y u u' a z h Z
local notation "F₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

variable {B K : ℝ}
local notation "T₁" => finish X Y u u' a z h Z
local notation "Y₀" => yValue Y a h d
local notation "L₀" => lValue X Y a h C
local notation "J₀" => jValue X Y u u' a h
local notation "Y₁" => ySpeed X Y u u' a h d
local notation "L₁" => lSpeed X Y u u' a h C
local notation "W₁" => workRate X Y u u' a h d C
local notation "V₁" => costTime X Y u u' a z h d C Z
local notation "B₁" => cutHeight X Y a h

theorem cost_version (q : Share H z)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hz : z ≤ exp (-(nSteps h:ℝ))) :
    CostVersion G₀ (ell h) (fun w => (S₁ w).E) (fun w => (S₁ w).cost) := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy',hy''⟩ := Laplace.version H.low
  have hu : G₀ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  have hv := (Measure.quasiMeasurePreserving_snd (μ := sample)).ae (hx'.and hy'')
  have h₁ := record_read H.ha hx hy' H.high.predictable H.low.predictable h z Z
  refine ⟨fun w => (record X' Y' u u' a z h Z w).cost,h₁.cost,?_⟩
  filter_upwards [live_ae q (tiny_le hz) hy hm hw,hu.ae_le hv] with w hw' hf
  have hh : agrees X Y X' Y' w.2 := hf
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact congrArg LogRates.cost (hh.rates hw hw'.inRect ⟨by linarith [ht.1,hw.lower],
    ht.2.trans (hw'.bounds (Z := Z) hw).2.2⟩ _ _ _ _)

theorem finish_time (q : Share H z)
    (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (he : ∀ n, AEMeasurable (fun w => Z w (Joint.Round.q n)) G₀)
    (hp : ∀ᵐ w ∂G₀, LikelihoodPath (ell h) (S₁ w).E (Z w)) :
    AEMeasurable T₁ G₀ ∧ AEMeasurable T₁ H₁ := by
  have : IsProbabilityMeasure G₀ := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  have hu : G₀ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  have hE : AEMeasurable (fun w => (S₁ w).E) G₀ :=
    (exit_time H h (exp (√(ell h))*z)).mono_ac hu
  have hk := cost_version (Z := Z) q hy hm hw hz
  have ht : AEMeasurable T₁ G₀ := stop_meas hE hk (Y := Z) he
    ((regular_ae q hy hm hw hs hz hp).mono fun _ h => h.path)
  exact ⟨ht,ht.mono_ac (withDensity_absolutelyContinuous _ _)⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.cost_version
#print axioms StableHeat.Growth.Sampling.finish_time

