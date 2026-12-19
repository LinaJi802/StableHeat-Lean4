import checks.OnePointLawByLimits
import checks.PropositionByCounts
import checks.PropositionByProjection
import checks.ScreenByMaxima

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Scales

theorem proposition32_by_limits : Proposition32.{u} := by
  intro a ha
  refine ⟨sharp_gap ha,?_⟩
  intro μ hμ b hb
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,hx⟩ := proposition31_by_counts.{0,0}.1 a ha μ
  obtain ⟨_,c,hc,C,hC,h⟩ := Statement.projected_mixing ((solution_iff (bundle hn) ha).mp hx) ha hμ hb
  refine ⟨c,hc,C,hC,?_⟩
  intro Ω' m' Q hQ 𝓖 M Y t hm hy
  filter_upwards [point_law_by_limits ha hn hx hm hy,h] with z hd hz hbox ε hε
  exact bounds_transfer hε.1 hd (hz hbox.1 hbox.2 ε hε)


theorem proposition34_by_limits : Proposition34.{u} := by
  intro a ha μ hμ η hη
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,hx⟩ := proposition31_by_counts.{0,0}.1 a ha μ
  filter_upwards [Statement.screening_by_projection ((solution_iff (bundle hn) ha).mp hx) ha hμ hη] with L hL
  obtain ⟨c,hc,c₁,h₁,c₂,h₂,c₃,h₃,C₀,h₀,h⟩ := hL
  refine ⟨c,hc,c₁,h₁,c₂,h₂,c₃,h₃,C₀,h₀,?_⟩
  intro Ω' m' Q hQ 𝓖 M Y t hm hy
  filter_upwards [point_law_by_limits ha hn hx hm hy,h] with z hd hz hbox J
  have he := hd.measure_mem_eq (measurable_event a L z.2 η c₁ c₂ c₃ C₀ J)
  exact (hz hbox.1 hbox.2 J).trans_eq (congrArg ENNReal.toReal he)

end Manuscript

#print axioms Manuscript.proposition32_by_limits
#print axioms Manuscript.proposition34_by_limits

