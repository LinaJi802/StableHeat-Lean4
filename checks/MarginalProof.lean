import checks.MarginalStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat


theorem proposition22 : Proposition22.{u,u'} := by
  intro a ha μ Ω m P hP 𝓕 N X v hn hx
  have S := (solution_iff (bundle hn) ha).mp hx
  refine ⟨fun s t h f hf V h₀ hv => Statement.marginal S ha h hf h₀ hv,?_⟩
  intro Ω' m' P' hP' 𝓕' N' Y v' hn' hy
  exact Statement.same_law S ((solution_iff (bundle hn') ha).mp hy) ha

end Manuscript

#print axioms Manuscript.proposition22

