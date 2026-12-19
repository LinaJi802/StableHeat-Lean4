import checks.IntervalProof
import checks.NormalizedMoment
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Ordered

theorem lemma41_alternate : Lemma41.{u} := by
  intro a ha hp R hR L hL
  obtain ⟨K,hK,b,hb,h⟩ := Statement.gain.{u} ha hp.2 hR hL
  refine ⟨K,hK,b,hb,?_⟩
  intro Ω m P hP 𝓕 N μ η X Y v w z hn ho he hz hb' hy hm
  obtain ⟨hi,h₂⟩ := moment_bound hz hR hm
  exact h ((pair_iff (bundle hn)).mp ho) he hz hb' hy hi h₂

theorem lemma42_alternate : Lemma42.{u} := by
  intro a ha hp β hβ
  filter_upwards [Statement.multi.{u} ha hp.2 hβ] with κ hk
  filter_upwards [hk] with L hL
  intro C hC c hc d hd
  obtain ⟨b,hb,h⟩ := hL C hC c hc d hd
  refine ⟨b,hb,?_⟩
  intro Ω m P hP 𝓕 N μ η X Y v w J z hn ho he hz hz' hs
  exact h ((pair_iff (bundle hn)).mp ho) he hz hz' (fun n h₁ h₂ => hs n ⟨h₁,h₂⟩)

end Manuscript

#print axioms Manuscript.lemma41_alternate
#print axioms Manuscript.lemma42_alternate

