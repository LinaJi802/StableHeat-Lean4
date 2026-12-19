import checks.MarginalStatement
import checks.Contract
import checks.MarginalFromLimits

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

/-- Proposition 2.2 in the order of its proof in the paper.
First moments precede extension of the conditional Laplace transform. -/
theorem proposition22_by_approximation : Proposition22.{u,u'} := by
  intro a ha μ Ω m P hP 𝓕 N X v hn hx
  have S := (solution_iff (bundle hn) ha).mp hx
  refine ⟨fun s t h f hf V h₀ hv => Details.direct_marginal S ha h hf h₀ hv,?_⟩
  intro Ω' m' P' hP' 𝓕' N' Y v' hn' hy
  exact Details.direct_same_law S ((solution_iff (bundle hn') ha).mp hy) ha

end Manuscript

#print axioms Manuscript.proposition22_by_approximation

