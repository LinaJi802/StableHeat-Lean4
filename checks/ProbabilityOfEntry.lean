import checks.AdmittedWindows
import checks.ActualCosts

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
variable {ρ σ M : ℝ}
local notation "Q₂" => observed X Y u u' a z h d C b δ Z
local notation "L₂" => period δ b
local notation "V₂" => days (ell h) L₂
local notation "Y₂" => Windows.paid Q₂ a b L₂ M
local notation "W₂" => Windows.spent Q₂ a ρ b (ell h) L₂ σ M

theorem early_sampling (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z) (hc : Envelope a ε)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (Mₜ 1 w / z)) ∂Q₀) ≤ L) :
    Budget H₁ (fun w => earlyFlag (ell h) (T₁ w)) (stopError a ε D R L h) := by
  obtain ⟨h₀,h₁,_⟩ := optional_stop q hd hc hy hm hw hs hz hl hI
  let _ := h₀
  let A := {w | T₁ w < ell h-1}
  have hf : NullMeasurableSet A H₁ := nullMeasurableSet_lt hM.time aemeasurable_const
  have he : (fun w => earlyFlag (ell h) (T₁ w)) = A.indicator (fun _ => (1:ℝ)) := by
    funext w
    by_cases hh : w ∈ A
    · rw [indicator_of_mem hh,earlyFlag,ite_eq_left (show T₁ w < ell h-1 from hh)]
    rw [indicator_of_notMem hh,earlyFlag,ite_eq_right (show ¬ T₁ w < ell h-1 from hh)]
  have hj := (integrable_const (μ := H₁) (1:ℝ)).indicator₀ hf
  refine ⟨ae_of_all _ fun _ => (flag_range _ _).1,he.symm ▸ hj,?_⟩
  rw [he,integral_indicator₀ hf,setIntegral_const,smul_eq_mul,mul_one]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top H₁ _) (measure_mono_ae ?_)) h₁
  filter_upwards [ready q hd hy hm hw hs hz ht hI] with w he' hg
  exact lt_of_lt_of_le (show T₁ w < ell h-1 from hg) (hw.span he'.1.1.1).1

theorem entry_bound (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z) (hc : Envelope a ε)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (Mₜ 1 w / z)) ∂Q₀) ≤ L)
    (hδ : 0 < δ) (hb : exp 1 < b) (hcut : 0 < M) :
    bracketMean H₁ (Windows.admitted Q₂ L₂ M) (ell h) L₂ ∈
      Icc ((V₂).real univ/ell h-stopError a ε D R L h-averageConstant a R D d c B C K/M) 1 := by
  let _ := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  let _ := hI.probability
  have h₀ := ready q hd hy hm hw hs hz ht hI
  have h₁ := early_sampling q hd hy hm hw hs hz ht hI hM hc hl
  have h₂ := gaverage q hd hy hm hw hs hz ht hI hM
  have h₃ : 0 < ell h := by linarith only [hw.lower]
  have h₄ := (period_pos hδ (log_gt_one hb).le).le
  have him : AEMeasurable (Function.uncurry (Windows.admitted Q₂ L₂ M)) ((H₁).prod V₂) := by
    obtain ⟨Q',hq,he⟩ := observed_versions H hw ht.guard.le ht.spatial.positive.le hδ hM.time b
    refine (hq.admitted_meas L₂ M).aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he.and h₀),
      Measure.quasiMeasurePreserving_snd.ae (days_in (ell h) L₂)] with t hv hu
    exact (hv.1 hv.2.1.1).admitted h₃.le h₄ (hw.span hv.2.1.1.1).1 hu M
  refine admitted_mass h₃ h₄ hcut him h₁ h₂ ?_
  filter_upwards [h₀,hM.old.drift,hM.ratio.drift] with w he ho hr
  obtain ⟨_,hj,hk,hl'⟩ := he
  obtain ⟨n,hn⟩ := hl'.exists
  have ht₁ := ho n
  have ht₂ := hr n
  rw [hn] at ht₁ ht₂
  have hi := (hk.estimate ⟨hk.horizon.1,le_rfl⟩ hj ht₁ ht₂).1
  exact hk.prior_budget hi L₂

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.early_sampling
#print axioms StableHeat.Growth.Sampling.entry_bound

