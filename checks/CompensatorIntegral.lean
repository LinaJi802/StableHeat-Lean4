import checks.EmptyHeat
import checks.JumpTerms

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump Remainders
variable {a b h x y : ℝ} {f g : ℝ → ℝ} (q : Jump.Tune)

def plusRoot (a u v : ℝ) := u^(1/a) + v^(1/a)

lemma mark_coefficients (a h x y) (f g : ℝ → ℝ) :
    minus a h x f g y = heat h (x-y)*Remainders.signed a (f y) (g y) ∧
    plus a h x f g y = heat h (x-y)*plusRoot a (f y) (g y) := by
  rw [Remainders.kernel]
  exact ⟨rfl,rfl⟩

theorem iterated_compensator (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hf : SPDE.Slice f) (hg : SPDE.Slice g) (x) :
    let A := total h x f g
    let D := diff h x f g
    Integrable (markTerm a q.δ q.L h x f g) ((volume : Measure ℝ).prod (nu a)) ∧
    compensator a q.δ q.L h x f g =
      ∫ y, ∫ l in Ioi (0:ℝ), q.rem D A
        (D + heat h (x-y) * Remainders.signed a (f y) (g y) * l)
        (A + heat h (x-y) * plusRoot a (f y) (g y) * l) ∂nu a := by
  have hi : Integrable (markTerm a q.δ q.L h x f g) ((volume : Measure ℝ).prod (nu a)) := by
    rw [markTerm_eq q]
    exact (q.charge_budget ha hh hf hg x).int
  refine ⟨hi,?_⟩
  rw [compensator_eq q ha hh hf hg,Jump.Tune.J,← markTerm_eq q,Geometric.spatial,
    integral_prod _ hi,Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ l ∂nu a, l ∈ Ioi (0:ℝ)
      from Levy.ae_pos a)]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.mark_coefficients
#print axioms Manuscript.Details.iterated_compensator

