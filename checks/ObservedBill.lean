import checks.BillAverage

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

theorem actual_bill (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z)
    (hδ : 0 < δ) (hb : exp 1 < b) (hc : 0 < ρ) :
    let E := (ell h*price a b)⁻¹ * (∫ t in Ioc 0 L₂, survival a ρ b t) *
      (∫ w, Windows.bill Q₂ (ell h) w ∂H₁)
    Integrable (Windows.bill Q₂ (ell h)) H₁ ∧
    bracketMean H₁ (Windows.lossAt Q₂ a ρ b (ell h) L₂) (ell h) L₂ ≤ E ∧
    E ≤ (20*timeCap a ρ)*b^(-(8/9:ℝ))/price a b := by
  let _ := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  let _ := hI.probability
  have h₀ := ready q hd hy hm hw hs hz ht hI
  have h₃ : 0 < ell h := by linarith only [hw.lower]
  have h₄ := (period_pos hδ (log_gt_one hb).le).le
  obtain ⟨Q',hq,he⟩ := observed_versions H hw ht.guard.le ht.spatial.positive.le hδ hM.time b
  refine average_bill H.ha hw.power hc (large_b hb) h₃ h₄ ?_ ?_ ?_
  · refine (hq.bill_meas (ell h)).aemeasurable.congr ?_
    filter_upwards [he,h₀] with w hh hu
    exact ((hh hu.1.1).bills h₃.le hu.1.2 a ρ b L₂).1
  · refine (hq.loss_meas a ρ b (ell h) L₂).aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he.and h₀)] with t hv
    exact congrFun ((hv.1 hv.2.1.1).bills h₃.le hv.2.1.2 a ρ b L₂).2 t.2
  filter_upwards [h₀] with w hu
  obtain ⟨_,_,hk,_⟩ := hu
  exact ⟨hk.cost_int,hk.cost_nn,hk.consumed⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.actual_bill

