import checks.JumpAverages
import checks.AverageByCalculus

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat
open Remainders

lemma pointwise_calculus (ha : a ∈ Ioo (1:ℝ) 2) : PointwiseEstimate a := by
  intro δ hδ L hL h hh f g hf hg x
  let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
  have hu := hf.internal
  have hv := hg.internal
  change Integrable (markTerm a q.δ q.L h x f g) _ ∧
    Integrable (mainTerm a q.δ q.L h x f g) ∧
    compensator a q.δ q.L h x f g ≤ 512*scalar a q.δ q.L h x f g + _
  rw [markTerm_eq q,compensator_eq q ha hh hu hv,scalar_eq q ha hh hu hv,total_eq,
    show mainTerm a q.δ q.L h x f g = q.scalar a h x f g from funext (mainTerm_eq q ha hh hu hv x)]
  exact ⟨(Details.charge_calculus q ha hh hu hv x).int,(q.scalar_bound ha.1 hh hu hv x).int,
    Details.compensator_uniform q ha hh hu hv x⟩

/-- Both parts of Lemma 2.10, through the tangent and the two coordinate
increments, followed by the two dyadic series. -/
theorem lemma210_by_calculus : Lemma210.{u} := by
  intro a ha
  refine ⟨pointwise_calculus ha,?_⟩
  intro μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy
  have hu := (dynamics_iff hn ha).mp hx
  have hv := (dynamics_iff hn ha).mp hy
  obtain ⟨C,hC,hb⟩ := Jump.Tune.comp_average_calculus SPDE.spatialWeight T hu hv ha hτ
  refine ⟨C,hC,?_⟩
  intro δ hδ L hL h hh hs
  let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
  obtain ⟨h₁,h₂⟩ := both_terms q ha hτ.le hh hn hx hy T
  refine ⟨(q.J_int_calculus SPDE.spatialWeight T hu hv ha hτ.le hh).congr h₁.symm,
    (q.S_int SPDE.spatialWeight hu hv ha hτ.le hh T).congr h₂.symm,?_⟩
  rw [Projection.raw_rate ha]
  refine (integral_congr_ae h₁).trans_le ((hb q h hh hs).trans_eq ?_)
  exact congrArg (fun r => 512*r + C*Jump.heatPow a h*q.scale a) (integral_congr_ae h₂.symm)

end Manuscript

#print axioms Manuscript.pointwise_calculus
#print axioms Manuscript.lemma210_by_calculus

