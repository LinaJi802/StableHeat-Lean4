import checks.ExactMassExit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}


open SourceStop


namespace AtExit
open Laplace
variable {τ : Ω → ℝ} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "R₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

local notation "K₀" => exp (√(ell h)) * z
local notation "σ₁" => clipped (capital X Y) (exp (√(ell h))*z)
local notation "A₁" => reached (capital X Y) (exp (√(ell h))*z)


def decay (a C R D L h : ℝ) :=
  80*C/floorGap a R D * ((L+1/exp 1)/√(ell h))

theorem decay_zero (a C R D L : ℝ) :
    Tendsto (decay a C R D L) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  unfold decay
  simpa only [Function.comp_def,mul_zero] using
    ((Real.tendsto_sqrt_atTop.comp ell_top).const_div_atTop
      (L+1/exp 1)).const_mul (80*C/floorGap a R D)

theorem exit_bound (q : Share H z) (hd : Roof a D) (hc : Envelope a C)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hz : z ≤ 1)
    (hl : (∫ w, min ((nSteps h:ℝ)+1) (log (Mₜ 1 w / z)) ∂Q₀) ≤ L)
    (J₁ : TiltInput P ℱ X Y u u' μ η a z h Z) :
    (H₁).real (event Mₜ K₀) ≤ decay a C R D L h := by
  have he := (Laplace.normalize q hd hz hy hm hw.step).2.1
  have hv := Laplace.floor_pos H.ha hd R
  have hu := hv.trans_le he
  have hj := mul_nonneg (by norm_num : (0:ℝ) ≤ 80) hc.1.le
  have heq : A₁ = {w | ∃ t ∈ Icc (0:ℝ) 1, exp (√(ell h))*z < Mₜ t w} :=
    Set.ext fun _ => SourceStop.first_by_one
  refine (cost_cap q hz hy hm hw J₁ hu hc).trans ?_
  rw [heq,decay]
  exact mul_le_mul (div_le_div_of_nonneg_left hj hv he)
    (by_jensen q hw.parameters.1 hw.parameters.2 hl).2 measureReal_nonneg
    (div_nonneg hj hv.le)

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.decay_zero
#print axioms StableHeat.Growth.Sampling.AtExit.exit_bound

