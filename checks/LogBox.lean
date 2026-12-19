import checks.EntropyConstants

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem jump_exp (hD : 0 < D) (hx : 0 ≤ x) (hz : 0 ≤ z) (v : ℝ) :
    exp (jump D v x z) = exp (-(v*z))*(1+boost D x z) := by
  have hw := (boost_bound hD hx hz).1
  rw [jump,sub_eq_add_neg,exp_add,Real.exp_log (by positivity),mul_comm]

/-- Equality of coefficients at each atom and each compensator element.
The weights n and i can vary independently. -/
theorem log_box (hD : 0 < D) (hx : 0 ≤ x) (hz : 0 ≤ z) (v b n i : ℝ) :
    (exp (jump D v x z) - 1) * (n-i) +
    (jump D v x z - exp (jump D v x z) + 1)*n =
    jump D v x z * (n-tilt b D v x z*i) + drift b D v x z*i := by
  rw [jump_exp hD hx hz,drift]
  ring

theorem box_integral {Ω : Type*} [MeasurableSpace Ω] (N I : Measure Ω)
    {j ρ : Ω → ℝ} (hj : Integrable j N) (he : Integrable (fun q => exp (j q)-1) N)
    (hi : Integrable (fun q => exp (j q)-1) I)
    (hρ : Integrable (fun q => ρ q*j q) I) :
    ((∫ q, exp (j q)-1 ∂N) - (∫ q, exp (j q)-1 ∂I)) +
      (∫ q, j q - exp (j q)+1 ∂N) =
    ((∫ q, j q ∂N) - (∫ q, ρ q*j q ∂I)) +
      (∫ q, ρ q*j q-(exp (j q)-1) ∂I) := by
  have heq : (fun q => j q - exp (j q)+1) = fun q => j q - (exp (j q)-1) := by
    funext q
    ring
  rw [heq,integral_sub hj he,integral_sub hρ hi]
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.jump_exp
#print axioms StableHeat.Growth.Sampling.log_box
#print axioms StableHeat.Growth.Sampling.box_integral

