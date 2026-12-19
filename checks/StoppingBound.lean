import checks.ChangedLaw

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Formula (4.9) with an explicit uniform error. Sending h to zero is
handled for a numerical function, independent of any sequence of putative
counterexamples. The activation threshold and the time interval are exact. -/

def stopError (a C D R L h : ℝ) :=
  80*C/Laplace.floorGap a R D * ((L + 1/exp 1)/√(ell h)) +
    exp (-ell h/10)/Laplace.floorGap a R D + (1024/9 + 2000*bracketConstant a)/ell h

theorem stopError_zero (a C D R L : ℝ) :
    Tendsto (stopError a C D R L) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h₁ := ((Real.tendsto_sqrt_atTop.comp ell_top).const_div_atTop
    (L+1/exp 1)).const_mul (80*C/Laplace.floorGap a R D)
  have h₂ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ell_top.atTop_div_const (by norm_num : (0:ℝ) < 10))).div_const (Laplace.floorGap a R D)
  have h₃ := ell_top.const_div_atTop (1024/9 + 2000*bracketConstant a)
  unfold stopError
  simpa only [Function.comp_def,mul_zero,zero_div,add_zero,neg_div] using
    (h₁.add h₂).add h₃

lemma Wide.parameters (hw : Wide a h) : 0 < √(ell h) ∧ √(ell h)+1 ≤ (nSteps h:ℝ)+1 := by
  have hl := hw.lower
  have hp : 0 < ell h := by linarith
  have h₁ : √(ell h) ≤ ell h := by nlinarith only [hl,Real.sq_sqrt hp.le]
  have h₂ : (ell h)^2 ≤ (nSteps h:ℝ) := Nat.le_ceil _
  exact ⟨Real.sqrt_pos.mpr hp,by nlinarith only [h₁,h₂,hl]⟩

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


theorem gstopprob (q : Share H z) (hd : Roof a D) (hc : Envelope a C)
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
  have he := LogSample.premature_bound h₂ (by linarith [hw.lower])
  have hv : (H₁).real (LogSample.leaves S₁) ≤ (H₁).real (beforeEnd Mₜ z (√(ell h))) := by
    refine ENNReal.toReal_mono (measure_ne_top H₁ _) (measure_mono_ae ?_)
    have h₃ : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
    filter_upwards [h₃.ae_le hL] with b hb hx
    exact clock_before (M := fun s => Mₜ s b.2) hx
      (show 0 ≤ b.1.1 from le_trans (by norm_num) hb.inRect.1.1)
  let _ : IsFiniteMeasure (Measure.withDensity G₀ F₁) := (inferInstance : IsFiniteMeasure H₁)
  have her := mass_exit q hd hz₁ hy hm hw hc (J₁.control hw hL)
    hw.parameters.1 hw.parameters.2 hl
  have hgd : (H₁).real (LogSample.lowStart (ell h) S₁) ≤
      exp (-ell h/10)/Laplace.floorGap a R D := by
    change (H₁).real (lowSample X Y a z h) ≤ _
    rw [measureReal_def,J₁.past _ (low_meas H hw z) (low_past H hw z)]
    exact low_probability q hd hz₁ hy hm hw
  exact ⟨inferInstance,he.1.trans (add_le_add (add_le_add (hv.trans her) hgd) le_rfl),he.2⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.stopError_zero
#print axioms StableHeat.Growth.Sampling.Wide.parameters
#print axioms StableHeat.Growth.Sampling.gstopprob

