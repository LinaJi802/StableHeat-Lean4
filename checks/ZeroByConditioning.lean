import checks.ZeroOnAllTimes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat
theorem zero_by_conditioning (a) (ha : a ∈ Ioo (1:ℝ) 2) : ZeroSolution.{u} a := by
  intro Ω m P hP 𝓕 N hn
  refine ⟨(dynamics_iff hn ha).mpr (SPDE.zero_solves _ ha.1),?_⟩
  exact fun _ _ hx => zero_from_conditional ha hn hx

theorem zero_by_conditional_mean (a) (ha : a ∈ Ioo (1:ℝ) 2) : ZeroSolution.{u} a := by
  intro Ω m P hP 𝓕 N hn
  refine ⟨(dynamics_iff hn ha).mpr (SPDE.zero_solves _ ha.1),?_⟩
  exact fun _ _ hx => zero_from_conditional_mean ha hn hx

end Manuscript

#print axioms Manuscript.zero_by_conditioning
#print axioms Manuscript.zero_by_conditional_mean

