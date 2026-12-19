import checks.ExitDecay
import checks.SeparateBoundaries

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


theorem optional_stop (q : Share H z) (hd : Roof a D) (hc : Envelope a C)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (Mₜ 1 w / z)) ∂Q₀) ≤ L)
    (J₁ : TiltInput P ℱ X Y u u' μ η a z h Z) :
    IsProbabilityMeasure H₁ ∧
    (H₁).real (LogSample.premature (ell h) S₁) ≤ stopError a C D R L h ∧
    ∀ᵐ b ∂H₁, (S₁ b).total (ell h) ≤ 9*spanTime h b.1.1 := by
  have hz₁ : z ≤ 1 := hz.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hL := live_ae q hz₁ hy hm hw
  let _ := Laplace.probability q hd hz₁ hy hm hw.step
  let _ := J₁.probability
  have h₂ := J₁.moments hw hL hs ⟨q.positive,hz⟩
  have he := LogSample.premature_separate_bound h₂ (by linarith [hw.lower])
  have hv : (H₁).real (LogSample.leaves S₁) ≤ (H₁).real (AtExit.event Mₜ (exp (√(ell h))*z)) := by
    refine ENNReal.toReal_mono (measure_ne_top H₁ _) (measure_mono_ae ?_)
    have h₃ : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
    filter_upwards [h₃.ae_le hL] with b hb hx
    obtain ⟨s,hs,hs'⟩ := clock_before (M := fun s => Mₜ s b.2) hx
      (show 0 ≤ b.1.1 from le_trans (by norm_num) hb.inRect.1.1)
    exact (SourceStop.first_le (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1,hs.2.le.trans hb.inRect.1.2⟩)
      hs').trans (WithTop.coe_le_coe.mpr hs.2.le)
  have her := AtExit.exit_bound q hd hc hy hm hw hz₁ hl J₁
  have hgd : (H₁).real (LogSample.lowStart (ell h) S₁) ≤
      exp (-ell h/10)/Laplace.floorGap a R D := by
    change (H₁).real (lowSample X Y a z h) ≤ _
    rw [measureReal_def,J₁.past _ (low_meas H hw z) (low_past H hw z)]
    exact low_probability q hd hz₁ hy hm hw
  exact ⟨inferInstance,he.1.trans (add_le_add (add_le_add (hv.trans her) hgd) le_rfl),he.2⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.optional_stop

