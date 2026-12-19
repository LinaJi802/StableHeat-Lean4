import checks.SmoothedSlope

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

/-- The two finite parts in the Jordan decomposition. -/
def posState (ν : SignedMeasure ℝ) : State :=
  ⟨ν.toJordanDecomposition.posPart, inferInstance⟩

def negState (ν : SignedMeasure ℝ) : State :=
  ⟨ν.toJordanDecomposition.negPart, inferInstance⟩

def jordanHeat (ν : SignedMeasure ℝ) (t x : ℝ) :=
  M t x (posState ν) - M t x (negState ν)

lemma jordanHeat_formula (ν : SignedMeasure ℝ) (t x : ℝ) :
    jordanHeat ν t x = (∫ y, K t (x-y) ∂ν.toJordanDecomposition.posPart) -
      (∫ y, K t (x-y) ∂ν.toJordanDecomposition.negPart) := by
  unfold jordanHeat M SPDE.eval
  simp_rw [Physical.heat_symm t x]
  rfl

lemma total_mass_tv (ν : SignedMeasure ℝ) :
    mass (posState ν)+mass (negState ν) = ν.totalVariation.real univ := by
  have he (μ : State) : mass μ = (μ : Measure ℝ).real univ := by
    rw [measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]; rfl
  rw [he,he,measureReal_def,measureReal_def,measureReal_def,SignedMeasure.totalVariation,
    add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.jordanHeat_formula
#print axioms Manuscript.Details.total_mass_tv

