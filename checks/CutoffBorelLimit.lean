import checks.TrueMassByTail
import checks.MeanBorelLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}

open Heat
variable {f g : ℝ → ℝ}


lemma evaluation_from_tail (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 ≤ t) (hf : BB f) :
    Integrable (fun w => SPDE.eval (state a d μ t w) f) (base a) := by
  obtain ⟨B,hB⟩ := hf.bound
  have hm := (SPDE.eval_meas hf).comp (mstate a d μ (measurable_const (a := t)) measurable_id')
  refine (((true_mass_by_tail ha hd μ).integrable (⟨t,ht⟩ : ℝ≥0)).const_mul B).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact bound_eval _ hB

lemma cutoff_borel_limit (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 ≤ t) (A : Set World)
    {w : ℕ → ℝ → ℝ} (hf : ∀ n, Data (w n)) (hb : ∀ n x, |w n x| ≤ C)
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ ω in A, SPDE.eval (state a d μ t ω) (w n) ∂base a) atTop
      (𝓝 (∫ ω in A, SPDE.eval (state a d μ t ω) f ∂base a)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => C * mass (state a d μ t ω))
    (fun n => (evaluation_from_tail ha hd μ ht (hf n).toBB).integrableOn.aestronglyMeasurable)
    ((mass_by_fatou ha hd μ ht).int.const_mul C).integrableOn
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω =>
      eval_limit _ (fun n => (hf n).meas) hb hl)
  rw [Real.norm_eq_abs]
  exact bound_eval _ (hb n)

end Details

end Manuscript

#print axioms Manuscript.Details.evaluation_from_tail
#print axioms Manuscript.Details.cutoff_borel_limit

