import checks.ActualCosts

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Explicit lower estimate at finite h, with a separate term for
each source of error in the average of (4.17). -/

def meanFloor (a C b L D R l e m : ℝ) :=
  ((days l L).real univ * entryValue a C b L D R -
    allowanceLoss a C b l L D R e (m*l))/l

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

theorem finite_lower (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z)
    (hδ : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ) (hcut : 0 < M) (hc : Envelope a ε)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (Mₜ 1 w / z)) ∂Q₀) ≤ L)
    (hp : ProductInput H₁ Q₂ a ρ b (ell h) L₂ M) :
    meanFloor a ρ b L₂ σ M (ell h) (stopError a ε D R L h) (averageConstant a R D d c B C K) ≤
      bracketMean H₁ Y₂ (ell h) L₂ := by
  let _ := Laplace.probability q hd (tiny_le hz) hy hm hw.step
  let _ := hI.probability
  have h₀ := ready q hd hy hm hw hs hz ht hI
  have he := path_costs q hd hy hm hw hs hz ht hI hM hδ hb hr hcut
  obtain ⟨hi,hj⟩ := window_meas (ρ := ρ) (σ := σ) (M := M) H hw ht.guard.le ht.spatial.positive.le
    hδ hb hM.time (h₀.mono fun _ h => h.1)
  have h₁ := early_budget q hd hy hm hw hs hz ht hI hM hc hl
  have h₂ := gaverage q hd hy hm hw hs hz ht hI hM
  have h₃ : 0 < ell h := by linarith only [hw.lower]
  have h₄ := (period_pos hδ (log_gt_one hb).le).le
  have h₅ := expected_loss h₁ h₂ H.ha hr.rate (large_b hb) h₃.le h₄ hr.roof.le hcut
  obtain ⟨hv,hu⟩ := joint_int hj h₅ (he.mono fun _ h => h.2)
  have h₆ := (entry_range H.ha hr.rate (large_b hb) h₄ hr.roof.le hcut).1.le
  exact product_average h₃ h₆ (he.mono fun _ h => h.1) hi hv hu hp

lemma mean_floor_eq (hl : 0 < l) (a C b L D R e m) :
    meanFloor a C b L D R l e m =
      ((days l L).real univ/l - m/R) * entryValue a C b L D R - 2*e -
        20*(∫ t in Ioc 0 L, survival a C b t)/price a b := by
  unfold meanFloor allowanceLoss priceLoss
  simp only [div_eq_mul_inv]
  have h₁ := inv_mul_cancel₀ hl.ne'
  ring_nf
  grind

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.finite_lower
#print axioms StableHeat.Growth.Sampling.mean_floor_eq

