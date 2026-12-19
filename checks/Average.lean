import checks.ActiveWindow

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Formula (4.13) under the displayed stochastic inputs. The constant
is independent of h, z, the probability space, the solutions and their
densities. In particular, finiteness of the expectation is a conclusion. -/

def averageConstant (a R D d c B C K : ℝ) :=
  allowance 1 c B (K+ratioConstant a) (initialRoof a d D * R)
    (initialRatio a R D C + p a/2)

lemma allowance_le (hc : 0 < c) (hl : 1 ≤ l) (hb : 0 ≤ b) (hx : 0 ≤ x) (B : ℝ) :
    allowance l c B k b (x + y * (l/2)) ≤ allowance 1 c B k b (x + y/2)*l := by
  have h₁ := le_mul_of_one_le_right (mul_nonneg (inv_nonneg.mpr hc.le) hb) hl
  have h₂ := le_mul_of_one_le_right hx hl
  unfold allowance
  linarith only [h₁,h₂]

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

theorem gaverage (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hI : TiltInput P ℱ X Y u u' μ η a z h Z)
    (hM : DriftInput H₁ X Y u u' a z h d C Z) :
    Budget H₁ V₁ (averageConstant a R D d c B C K * ell h) := by
  have hh := ready q hd hy hm hw hs hz ht hI
  have ht' := cost_meas H hw ht.guard.le ht.spatial.positive.le hM.time
    (hh.mono fun _ hb => hb.1)
  have hR : 0 ≤ R := (show 0 ≤ eval η (window (1/32) 1 0) from
    integral_nonneg (window_data (by norm_num : (0:ℝ) ≤ 1/32) 1 0).nn).trans hy
  have hb : 0 ≤ initialRoof a d D * R := by
    have hD := hd.1
    have h₀ := ht.guard
    unfold initialRoof
    positivity
  have hx := initialRatio_pos H.ha hd ht.spatial.positive R
  have hz₁ := tiny_le hz
  let _ := Laplace.probability q hd hz₁ hy hm hw.step
  let _ := hI.probability
  have hi : Budget H₁ (fun b => L₀ b (ell h/2)) (initialRatio a R D C + p a * (ell h/2)) :=
    (hI.starting q hd hz₁ hy hm hw ht.spatial).2
  have hl : 1 ≤ ell h := by linarith [hw.lower]
  have hu := localized_average (j := J₀) (L' := L₀) ht.damping (zero_le_one.trans hl) hb ht.cost
    (ht.logCost H.ha).le hi hM.old hM.ratio (hh.mono fun _ h => h.2) ht'
  exact hu.bigger (allowance_le ht.damping hl hb hx.le B)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.allowance_le
#print axioms StableHeat.Growth.Sampling.gaverage

