import checks.GapProof
import checks.TransportMixing
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Scales

theorem proposition32 : Proposition32.{u} := by
  intro a ha
  refine ⟨sharp_gap ha,?_⟩
  intro μ hμ b hb
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,hx⟩ := existence a ha μ
  obtain ⟨_,c,hc,C,hC,h⟩ := Statement.mixing ((solution_iff (bundle hn) ha).mp hx) ha hμ hb
  refine ⟨c,hc,C,hC,?_⟩
  intro Ω' m' Q hQ 𝓖 M Y t hm hy
  filter_upwards [point_distribution ha hn hx hm hy,h] with z hd hz hbox ε hε
  exact bounds_transfer hε.1 hd (hz hbox.1 hbox.2 ε hε)

end Manuscript

#print axioms Manuscript.proposition32

