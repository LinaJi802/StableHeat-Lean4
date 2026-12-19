import checks.RateBounded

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


theorem finite_rates_ae (q : Share H z)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ))) :
    ∀ᵐ w ∂G₀, FiniteRates (S₁ w).P (ell h/2) (S₁ w).E := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy',hy''⟩ := Laplace.version H.low
  have hu : G₀ ≪ sample.prod P := withDensity_absolutelyContinuous _ _
  have hv := (Measure.quasiMeasurePreserving_snd (μ := sample)).ae
    ((hx'.and hy'').and H.high.cadlag)
  have h₁ := record_read H.ha hx hy' H.high.predictable H.low.predictable h z Z
  filter_upwards [live_ae q (tiny_le hz) hy hm hw,hu.ae_le hv] with w hw' hf
  obtain ⟨B,hB⟩ := hw'.rates_bounded (Z := Z) hw hs ⟨q.positive,hz⟩ hf.2
  have hh : agrees X Y X' Y' w.2 := hf.1
  have hr := h₁.comp ((measurable_const (a := w)).prodMk (measurable_id' (α := ℝ)))
  refine hr.finite_rates ?_ hB
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hh.rates hw hw'.inRect ⟨by linarith [ht.1,hw.lower],
    ht.2.trans (hw'.bounds (Z := Z) hw).2.2⟩ _ _ _ _

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.finite_rates_ae

