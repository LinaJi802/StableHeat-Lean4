import checks.HeatIdentityProof
import checks.HeatByIntegration

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Remainders
theorem lemma213_by_integration : Lemma213.{u} := by
  intro a ha μ τ hτ T ht Ω m P hP 𝓕 N X Y u₀ v hn hx hy δ hδ L hL
  let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
  let D := deficit P τ T δ L X Y u₀ v
  let B := Physical.deficit q τ T P (extendX X) (extendX Y) (extendD u₀) (extendD v)
  have eq (h : ℝ) (hh : 0 < h) : D h = B h := deficit_eq q ha hτ.le hh hn hx hy T
  have ef (h : ℝ) (hh : h ∈ Ioc (0:ℝ) 1) := flux_eq q ha hτ.le hh hn hx hy T
  obtain ⟨htend,hpos,hint,hder⟩ := Physical.identity_by_integration q ((dynamics_iff hn ha).mp hx)
    ((dynamics_iff hn ha).mp hy) ha hτ.le ht.le
  refine ⟨htend.congr' ?_,fun h hh => (hpos h hh).trans_eq (eq h hh.1).symm,
    hint.congr_fun (fun h hh => (ef h hh).symm) measurableSet_Ioc,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (eq h hh).symm
  intro h hh
  have ed : D =ᶠ[𝓝 h] B := by
    filter_upwards [Ioi_mem_nhds hh.1] with t h' using eq t h'
  have hd := (hder h hh).1.congr_of_eventuallyEq ed
  refine ⟨hd.differentiableAt,?_⟩
  change score P T q.δ q.L X Y T h - score P T q.δ q.L X Y τ h =
    -deriv D h + flux P τ T a q.δ q.L u₀ v h
  rw [score_eq q ha (hτ.trans ht).le hh.1 hn hx hy,score_eq q ha hτ.le hh.1 hn hx hy,
    ed.deriv_eq,ef h ⟨hh.1,hh.2.le⟩]
  exact (hder h hh).2

end Manuscript

#print axioms Manuscript.lemma213_by_integration

