import checks.LimitReflection

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

namespace Rigidity
open Heat StableHeat.Rigidity
variable {a x y t s A B C d b : ℝ} {f g h w u v : ℝ → ℝ}
lemma actual (ha : a ∈ Ioo (1:ℝ) 2) : Solves a (StableHeat.F a) :=
  Entrance.solves (Shooting.canonical a ha) (Shooting.canonical_even ha)

end Rigidity

end Details

end Manuscript

#print axioms StableHeat.Rigidity.Solves
#print axioms StableHeat.Rigidity.gaussianBound
#print axioms StableHeat.Rigidity.wr
#print axioms StableHeat.Rigidity.relative
#print axioms StableHeat.Rigidity.weightPair
#print axioms Manuscript.Details.Rigidity.actual
#print axioms StableHeat.Rigidity.wr_derivative
#print axioms StableHeat.Rigidity.weight_pos
#print axioms StableHeat.Rigidity.relative_derivative
