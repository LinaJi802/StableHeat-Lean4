import checks.LaplaceBeforeBorel

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

theorem mean_eval_limit (h : SPDE.Solution N₀ μ X u) (ht : 0 ≤ t) (A : Set Ω)
    {w : ℕ → ℝ → ℝ} (hf : ∀ n, Data (w n)) (hb : ∀ n x, |w n x| ≤ B)
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (φ x))) :
    Tendsto (fun n => ∫ ω in A, eval (X t ω) (w n) ∂P) atTop
      (𝓝 (∫ ω in A, eval (X t ω) φ ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => B * mass (X t ω))
    (fun n => (h.eval_integrable ht (hf n)).integrableOn.aestronglyMeasurable)
    ((h.mass_bound ht).1.const_mul B).integrableOn
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω =>
      eval_limit _ (fun n => (hf n).meas) hb hl)
  rw [Real.norm_eq_abs]
  exact bound_eval _ (hb n)

theorem heat_eval_limit {w : ℕ → ℝ → ℝ} (hf : ∀ n, Data (w n)) (hb : ∀ n x, |w n x| ≤ B)
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (φ x))) (t x : ℝ) :
    Tendsto (fun n => Heat.P t (w n) x) atTop (𝓝 (Heat.P t φ x)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => ((hf n).toBB.integral t x).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => hl (x + √t*y))
  rw [Real.norm_eq_abs]
  exact hb n _

end Details

end Manuscript

#print axioms Manuscript.Details.mean_eval_limit
#print axioms Manuscript.Details.heat_eval_limit

