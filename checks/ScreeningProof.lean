import checks.ScreeningEvents
import checks.PointDistribution
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Scales

theorem proposition34 : Proposition34.{u} := by
  intro a ha μ hμ η hη
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,hx⟩ := existence a ha μ
  filter_upwards [Statement.screening ((solution_iff (bundle hn) ha).mp hx) ha hμ hη] with L hL
  obtain ⟨c,hc,c₁,h₁,c₂,h₂,c₃,h₃,C₀,h₀,h⟩ := hL
  refine ⟨c,hc,c₁,h₁,c₂,h₂,c₃,h₃,C₀,h₀,?_⟩
  intro Ω' m' Q hQ 𝓖 M Y t hm hy
  filter_upwards [point_distribution ha hn hx hm hy,h] with z hd hz hbox J
  have he := hd.measure_mem_eq (measurable_event a L z.2 η c₁ c₂ c₃ C₀ J)
  exact (hz hbox.1 hbox.2 J).trans_eq (congrArg ENNReal.toReal he)

end Manuscript

#print axioms Manuscript.proposition34

