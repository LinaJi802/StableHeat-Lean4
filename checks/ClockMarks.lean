import checks.SpaceMarks


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def dI (a r : ℝ) : Measure (ℝ × ℝ) := ENNReal.ofReal r • marks a

lemma full_integral (hr : 0 ≤ r) (a V f g K) :
    (∫ q, field a V f g K q ∂dI a r) = full a r V f g K := by
  rw [dI,integral_smul_measure,ENNReal.toReal_ofReal hr,smul_eq_mul,full]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.full_integral

