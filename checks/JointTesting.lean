import checks.ZoomSolution
import checks.TransportTrace
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

lemma normalize_eval (μ : State) (f : ℝ → ℝ) :
    eval μ f = mass μ * ∫ y, f y ∂(μ.normalize : Measure ℝ) := by
  have he : (μ : Measure ℝ) = μ.mass • (μ.normalize : Measure ℝ) := by
    exact (congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize).trans
      (FiniteMeasure.toMeasure_smul μ.mass μ.normalize.toFiniteMeasure)
  rw [eval,he,integral_smul_nnreal_measure]
  rfl

lemma dirac_product {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    (hb : ∀ t x, |F t x| ≤ B) (μ : ProbabilityMeasure ℝ) (t : ℝ) :
    (∫ p, Function.uncurry F p ∂((diracProba t).prod μ : Measure (ℝ × ℝ))) =
      ∫ y, F t y ∂(μ : Measure ℝ) := by
  have hi : Integrable (Function.uncurry F) ((Measure.dirac t).prod (μ : Measure ℝ)) :=
    (integrable_const B).mono' hc.measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hb _ _))
  rw [ProbabilityMeasure.toMeasure_prod]
  change (∫ p, Function.uncurry F p ∂(Measure.dirac t).prod (μ : Measure ℝ)) = _
  rw [integral_prod _ hi,integral_dirac]
  rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.normalize_eval
#print axioms StableHeat.Growth.Sampling.dirac_product

