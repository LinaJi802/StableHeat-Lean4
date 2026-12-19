import checks.IntervalProof
import checks.NormalizedMoment
import checks.StoppedGain
import checks.MultiByStopping
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Ordered

theorem lemma41_by_stopping : Lemma41.{u} := by
  intro a ha hp R hR L hL
  obtain ⟨K,hK,b,hb,h⟩ := Statement.gain_by_stopping.{u} ha hp.2 hR hL
  refine ⟨K,hK,b,hb,?_⟩
  intro Ω m P hP 𝓕 N μ η X Y v w z hn ho he hz hb' hy hm
  obtain ⟨hi,h₂⟩ := moment_bound hz hR hm
  exact h ((pair_iff (bundle hn)).mp ho) he hz hb' hy hi h₂

theorem lemma42_by_stopping : Lemma42.{u} := by
  intro a ha hp β hβ
  filter_upwards [Statement.multi_by_stopping.{u} ha hp.2 hβ] with κ hk
  filter_upwards [hk] with L hL
  intro C hC c hc d hd
  obtain ⟨b,hb,h⟩ := hL C hC c hc d hd
  refine ⟨b,hb,?_⟩
  intro Ω m P hP 𝓕 N μ η X Y v w J z hn ho he hz hz' hs
  exact h ((pair_iff (bundle hn)).mp ho) he hz hz' (fun n h₁ h₂ => hs n ⟨h₁,h₂⟩)

end Manuscript

#print axioms Manuscript.lemma41_by_stopping
#print axioms Manuscript.lemma42_by_stopping


