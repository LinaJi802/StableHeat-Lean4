import checks.GroundInDomain

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space}
open StableHeat.Gap
variable {l a : ℝ} {p q : graph}

/-- The normalized mode is positive on the whole real line. Its class belongs
to the operator domain. All ground vectors, including zero, are represented. -/
theorem K_ground (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ (g w : ℝ → ℝ) (x : Space), H1 g w ∧ ⇑x =ᵐ[m] g ∧ (∀ t, 0 < g t) ∧
      ‖x‖ = 1 ∧ (x,Lambda a • x) ∈ (K ha).graph ∧
      ∀ y : Space, (y,Lambda a • y) ∈ (K ha).graph → ∃ c : ℝ, y = c • x := by
  obtain ⟨G⟩ := Lambda_ground ha
  refine ⟨G.unit,G.dunit,entry G.unit_mem.f_mem,G.unit_mem,entry_ae G.unit_mem.f_mem,
    G.unit_pos,?_,realized_eigen (potential_bound ha) G.unit_mem
      (green (potential_bound ha) G.unit_mem (G.unit_classical (potential_even ha))),fun _ => K_simple ha G⟩
  have h := norm_ae (entry_ae G.unit_mem.f_mem)
  rw [G.unit_norm] at h
  nlinarith [norm_nonneg (entry G.unit_mem.f_mem)]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.K_ground

