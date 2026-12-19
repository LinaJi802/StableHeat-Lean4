import checks.TimeAfterExit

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


lemma centers (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hz : 0 < z)
    (hc : Envelope a C) (hst : s ≤ t) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) :
    (∫⁻ x, ENNReal.ofReal (Laplace.score a z (t+h) x s μ η) *
      ENNReal.ofReal (exitWeight h s t) ∂places) ≤
      (ENNReal.ofReal C * ENNReal.ofReal ((mass μ-mass η)/z)) *
        ENNReal.ofReal ((t+h-s)^(-γ a-1/4)) := by
  have h₁ := (score_profile ha hc hz (by linarith : s < t+h) ho).cap
  have hr : 0 < t+h-s := by linarith
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left h₁ _).trans ?_
  rw [exitWeight,show -γ a-1/4 = -γ a + -(1/4:ℝ) by ring,rpow_add hr,
    ENNReal.ofReal_mul (mul_nonneg hc.1.le (rpow_pos_of_pos hr _).le),
    ENNReal.ofReal_mul hc.1.le,ENNReal.ofReal_mul (rpow_pos_of_pos hr _).le]
  exact le_of_eq (by ring)

def slice (a z h s : ℝ) (μ η : State) (b : ℝ × ℝ) : ℝ≥0∞ :=
  if s ≤ b.1 then ENNReal.ofReal (Laplace.score a z (b.1+h) b.2 s μ η) *
    ENNReal.ofReal (exitWeight h s b.1) else 0

lemma slice_meas (ha : a ∈ Ioo (1:ℝ) 2) (z h s μ η) :
    Measurable (slice a z h s μ η) := by
  have hf (ν : State) := Laplace.moving ha (I := ℝ × ℝ) (measurable_const (a := ν))
    (measurable_fst.add (measurable_const (a := h))) measurable_snd (measurable_const (a := s))
  have hx : Measurable (fun b : ℝ × ℝ => ENNReal.ofReal (exitWeight h s b.1)) := by
    unfold exitWeight; fun_prop
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
    ((((hf η).sub (hf μ)).div_const z).ennreal_ofReal.mul hx) measurable_const

end AtExit

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.AtExit.centers
#print axioms StableHeat.Growth.Sampling.AtExit.slice_meas

