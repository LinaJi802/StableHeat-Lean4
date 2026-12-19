import checks.LinearizedGenerator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}

def mixed (φ ψ : ℝ → ℝ) (μ : State) := transform φ μ * SPDE.eval μ ψ

lemma mixed_nn (hg : Data ψ) (φ : ℝ → ℝ) (μ : State) : 0 ≤ mixed φ ψ μ :=
  mul_nonneg (transform_nn _ _) (eval_nn _ hg.nn)

lemma mixed_meas (hf : Data φ) (hg : Data ψ) : Measurable (mixed φ ψ) :=
  (transform_meas hf.meas hf.nn).mul (eval_meas_nn hg.meas hg.nn)

lemma mixed_integrable (hx : SPDE.Solution N μ X u) (ht : 0 ≤ t)
    (hf : Data φ) (hg : Data ψ) : Integrable (fun w => mixed φ ψ (X t w)) P := by
  apply (hx.eval_integrable ht hg).mono'
    ((mixed_meas hf hg).comp ((hx.adapted _ ht).mono (ℱ.le _) le_rfl)).aestronglyMeasurable
  refine ae_of_all _ fun w => ?_
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (mixed_nn hg _ _)]
  exact mul_le_of_le_one_left (eval_nn _ hg.nn) (transform_le hf _)

lemma transform_slope_bound (hf : Data φ) (hg : Data ψ) (hd : 0 < δ) (μ : State) :
    ‖(transform φ μ - transform (fun y => φ y + δ*ψ y) μ)/δ‖ ≤ SPDE.eval μ ψ := by
  have he := eval_nn μ hg.nn
  have hv : 0 ≤ 1-exp (-(δ*SPDE.eval μ ψ)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le he)))
  rw [transform_add hf (hg.scale hd.le),← mul_one_sub,show transform (fun y => δ*ψ y) μ = exp (-(δ*SPDE.eval μ ψ)) by rw [transform,eval_scale],
    Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg (transform_nn _ _) hv) hd.le),
    div_le_iff₀' hd]
  exact (mul_le_of_le_one_left hv (transform_le hf μ)).trans
    (small_exp (mul_nonneg hd.le he)).2

theorem transform_direction (hx : SPDE.Solution N μ X u) (ht : 0 ≤ t)
    (hf : Data φ) (hg : Data ψ) (A : Set Ω) :
    Tendsto (fun n : ℕ =>
      ((∫ w in A, transform φ (X t w) ∂P) -
        ∫ w in A, transform (fun y => φ y+mesh n*ψ y) (X t w) ∂P)/mesh n)
      atTop (𝓝 (∫ w in A, mixed φ ψ (X t w) ∂P)) := by
  let k (n : ℕ) := fun y => φ y+mesh n*ψ y
  have hk (n) : Data (k n) := hf.add (hg.scale (mesh_pos n).le)
  have hi := (hx.transform_integrable ht hf.meas hf.nn).integrableOn (s := A)
  have hj (n) := (hx.transform_integrable ht (hk n).meas (hk n).nn).integrableOn (s := A)
  have hd := tendsto_integral_of_dominated_convergence
    (F := fun n w => (transform φ (X t w)-transform (k n) (X t w))/mesh n)
    (f := fun w => mixed φ ψ (X t w))
    (fun w => SPDE.eval (X t w) ψ)
    (fun n => ((hi.sub (hj n)).div_const _).aestronglyMeasurable)
    (hx.eval_integrable ht hg).integrableOn
    (fun n => ae_of_all _ fun _ => transform_slope_bound hf hg (mesh_pos n) _)
    (ae_of_all _ fun _ => transform_derivative hf hg _)
  apply hd.congr'
  refine .of_forall fun n => ?_
  dsimp only
  rw [integral_div,integral_sub hi (hj n)]

end Details

end Manuscript

#print axioms Manuscript.Details.mixed_integrable
#print axioms Manuscript.Details.transform_slope_bound
#print axioms Manuscript.Details.transform_direction

