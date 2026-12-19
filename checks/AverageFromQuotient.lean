import checks.AverageMonotone

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}

lemma quotient_range_sup (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Data g)
    (he : 0 < ε) (s z : ℝ) :
    |quotient a ε f g s z| ≤ sSup (range fun y => |quotient a ε f g s y|) := by
  obtain ⟨D,hD⟩ := hg.bound
  refine le_csSup ?_ ⟨z,rfl⟩
  refine ⟨D,?_⟩
  rintro _ ⟨x,rfl⟩
  have h := quotient_bounds ha hf hg he s x
  dsimp only
  rw [abs_of_nonneg h.1]
  exact h.2.trans ((le_abs_self _).trans (P_bound hD s x))

theorem average_from_quotient (H : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Data f) (hg : Data g) (hs : 0 ≤ s)
    (hB : ∀ ε > 0, sSup (range fun z => |quotient a ε f g s z|) ≤ B) :
    Integrable (fun w => exp (-eval (X s w) f) * eval (X s w) g) P ∧
    (∫ w, exp (-eval (X s w) f) * eval (X s w) g ∂P) ≤ B * mass μ := by
  have h₁ := H.eval_integrable hs hf
  have h₂ := H.eval_integrable hs hg
  have hn (w) := eval_nn (X s w) hf.nn
  have hm (w) := eval_nn (X s w) hg.nn
  refine ⟨avg_integrable h₁ h₂ hn hm,le_of_tendsto (avg_limit h₁ h₂ hn hm) ?_⟩
  filter_upwards with n
  have he := mesh_pos n
  have h := H.laplace_quotient ha hf hg he hs
  exact ((h.1.trans h.2.1).trans_le h.2.2).trans
    ((le_abs_self _).trans (bound_eval μ (fun z =>
      (quotient_range_sup ha hf hg he s z).trans (hB _ he))))

end Details

end Manuscript

#print axioms Manuscript.Details.quotient_range_sup
#print axioms Manuscript.Details.average_from_quotient

