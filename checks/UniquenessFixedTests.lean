import checks.OrderedUniqueness
import checks.LemmaByFixedTests

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
theorem fixed_unique (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (μ : State) :
    SPDE.UniqueAt.{u} a μ := by
  intro Ω m P hP ℱ N X Y u v hx hy
  exact SPDE.of_fixed_times hx.cadlag hy.cadlag fun _ ht =>
    ordered_state hx hy (fun q _ _ => increments_by_fixed_tests q hx hy ha) ha hl ht

end Details

end Manuscript

#print axioms Manuscript.Details.fixed_unique

