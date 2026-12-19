import StableHeat.Randomized.Mean
import StableHeat.Selection.Plenty

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Mix (grid Bounds)
variable {a d c L η : ℝ} {μ : State} {U : Rule}

def scoreFn (U : Rule) (a d : ℝ) (μ : State) (p : World × ℝ × ℝ) :=
  rating U a d μ p.1 p.2.1 p.2.2

/-- Fubini in the order in (3.16), with real-valued expectations. -/
theorem score_fubini (U : Rule) (a d : ℝ) (μ : State) :
    Integrable (scoreFn U a d μ) ((base a).prod (spacetime.restrict box)) ∧
    ENNReal.ofReal (∫ w, (∫ z in box, rating U a d μ w z.1 z.2 ∂spacetime) ∂base a) =
      scoreMean U a d μ := by
  have hm : Measurable (scoreFn U a d μ) :=
    mrating U a d μ measurable_fst measurable_snd.fst measurable_snd.snd
  have hf : IsFiniteMeasure (spacetime.restrict box) :=
    ⟨by rw [Measure.restrict_apply_univ,box_mass]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (scoreFn U a d μ) ((base a).prod (spacetime.restrict box)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    have hz := rating_range U a d μ p.1 p.2.1 p.2.2
    rw [Real.norm_eq_abs,scoreFn,abs_of_nonneg hz.1]
    exact hz.2
  refine ⟨hi,?_⟩
  have hn : 0 ≤ᵐ[(base a).prod (spacetime.restrict box)] scoreFn U a d μ :=
    ae_of_all _ fun _ => (rating_range ..).1
  exact (congrArg ENNReal.ofReal (integral_prod _ hi).symm).trans
    ((ofReal_integral_eq_lintegral_ofReal hi hn).trans (lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable))

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.score_fubini

