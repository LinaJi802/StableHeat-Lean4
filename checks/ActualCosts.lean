import checks.ObservationVersions

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! All three charges evaluated under the law of the observed solutions.
The early cost uses the probability estimate of (4.9). -/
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

lemma early_budget (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z) (hc : Envelope a ε)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (Mₜ 1 w / z)) ∂Q₀) ≤ L) :
    Budget H₁ (fun w => earlyFlag (ell h) (T₁ w)) (stopError a ε D R L h) := by
  obtain ⟨h₀,h₁,_⟩ := gstopprob q hd hc hy hm hw hs hz hl hI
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

theorem path_costs (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z)
    (hδ : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ) (hcut : 0 < M) :
    ∀ᵐ w ∂H₁,
      WideScreen Q₂ a ρ b (ell h) L₂ σ M w ∧
      Budget V₂ (W₂ w) (allowanceLoss a ρ b (ell h) L₂ σ M
        (earlyFlag (ell h) (T₁ w)) (V₁ w)) := by
  have hu : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
  have hv := live_ae q (tiny_le hz) hy hm hw
  filter_upwards [hu.ae_le hv,ready q hd hy hm hw hs hz ht hI,hM.old.drift,hM.ratio.drift]
    with w hw' he h₁ h₂
  obtain ⟨_,hj,hk,hl⟩ := he
  refine ⟨hw'.screen hw q.positive hδ hb hr hcut ht.guard.le hk hl,?_⟩
  obtain ⟨n,hn⟩ := hl.exists
  have ht₁ := h₁ n
  have ht₂ := h₂ n
  rw [hn] at ht₁ ht₂
  have hi := (hk.estimate ⟨hk.horizon.1,le_rfl⟩ hj ht₁ ht₂).1
  exact hk.waste_budget H.ha hr.rate (large_b hb) (period_pos hδ (log_gt_one hb).le).le
    hr.roof.le hcut hi

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.early_budget
#print axioms StableHeat.Growth.Sampling.path_costs

