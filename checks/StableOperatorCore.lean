import checks.OperatorCore

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

variable {a : ℝ}

def killedTests (a : ℝ) : Set (Space × Space) :=
  {z | ∃ φ : ℝ → ℝ, Test φ ∧ ⇑z.1 =ᵐ[m] φ ∧ ⇑z.2 =ᵐ[m] Details.killed a φ}

theorem K_core (ha : a ∈ Ioo (1:ℝ) 2) :
    closure (killedTests a) = ((K ha).graph : Set (Space × Space)) := by
  have he : killedTests a = operatorTests (potential_bound ha) := by
    ext z
    constructor
    · rintro ⟨φ,hφ,hx,hy⟩
      exact ⟨φ,hφ,Prod.ext (Lp.ext ((entry_ae (test_mem hφ)).trans hx.symm))
        (Lp.ext ((testAction_eq (potential_bound ha) hφ).trans hy.symm))⟩
    rintro ⟨φ,hφ,rfl⟩
    exact ⟨φ,hφ,entry_ae (test_mem hφ),testAction_eq (potential_bound ha) hφ⟩
  rw [he]
  exact operator_core _ (fun t => (potential_pos ha t).le)

theorem K_test_extension (ha : a ∈ Ioo (1:ℝ) 2) {P : Space × Space → Prop}
    (hc : IsClosed {z | P z}) (ht : ∀ x y : Space, ∀ φ : ℝ → ℝ, Test φ →
      ⇑x =ᵐ[m] φ → ⇑y =ᵐ[m] Details.killed a φ → P (x,y))
    (he : (x,y) ∈ (K ha).graph) : P (x,y) := by
  have hs : killedTests a ⊆ {z | P z} := by
    rintro ⟨u,v⟩ ⟨φ,hφ,hx,hy⟩
    exact ht u v φ hφ hx hy
  exact closure_minimal hs hc (show (x,y) ∈ closure (killedTests a) by rw [K_core ha]; exact he)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.killedTests
#print axioms Manuscript.Sobolev.K_core
#print axioms Manuscript.Sobolev.K_test_extension

