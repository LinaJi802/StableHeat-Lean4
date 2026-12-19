import checks.LogDeficit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Shooting
variable {a : ℝ}

lemma deficit_x (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    HasDerivAt (deficit a l)
      ((canonical a ha).D x - deriv (stepU a l) x) x := by
  unfold deficit
  rw [F_eq ha]
  exact ((canonical a ha).dF x).sub (step_dx ha l x).differentiableAt.hasDerivAt

lemma deficit_xx (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    HasDerivAt (deriv (deficit a l))
      (2*StableHeat.F a x^a - 2*p a*StableHeat.F a x - x*(canonical a ha).D x -
        deriv (deriv (stepU a l)) x) x := by
  rw [show deriv (deficit a l) = (canonical a ha).D - deriv (stepU a l)
        from funext fun y => (deficit_x ha l y).deriv, F_eq ha]
  exact ((canonical a ha).ode x).sub (step_dxx ha l x).differentiableAt.hasDerivAt

theorem deficit_time (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    HasDerivAt (fun v => deficit a v x)
      (1/2*(deriv (deriv (deficit a l)) x + x * deriv (deficit a l) x) +
        p a*deficit a l x - (StableHeat.W a x - remainder a l x)*deficit a l x) l := by
  apply ((step_evolution ha l x).const_sub (StableHeat.F a x)).congr_deriv
  rw [step_linearization ha, (deficit_xx ha l x).deriv, (deficit_x ha l x).deriv]
  unfold deficit p
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.deficit_x
#print axioms Manuscript.Details.deficit_xx
#print axioms Manuscript.Details.deficit_time

