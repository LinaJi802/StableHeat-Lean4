import checks.AllPoints

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


def average (a d : ℝ) (μ : State) (L T x : ℝ) :=
  ∫ ω, exp (-(L * density a d μ T ω x)) ∂base a

lemma test_int (a d μ T x) (hL : 0 ≤ L) :
    Integrable (fun ω => exp (-(L * density a d μ T ω x))) (base a) := by
  have hm := (((predictable a d μ).sample T x).const_mul L).neg.exp
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hL (density_nn _ _ _ _ _ _))

/-- Point-source comparison on either side of a restart. The bound is independent
of the starting state and of the location of observation. -/
theorem point_error (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hT : 0 < T) (hL : 0 ≤ L) (x : ℝ) :
    transform (diracTest a L T x) μ - average a d μ L T x ∈
      Icc 0 (mixed a d * (2 * L * Form.Z * √T)) := by
  let f := fun n y => L * heatTest (mesh n) x y
  have hf n : Data (f n) := (heatTest_data (mesh_pos n) x).scale hL
  have hv : Tendsto (fun n => ∫ ω, transform (f n) (state a d μ T ω) ∂base a) atTop
      (𝓝 (average a d μ L T x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((transform_meas (hf n).meas (hf n).nn).comp
        (mstate a d μ measurable_const measurable_id')).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun _ => transform_bound (hf _).nn _) ?_
    filter_upwards [all_points ha hd μ hT] with ω hω
    simp only [transform,f,eval_scale]
    exact Real.continuous_exp.continuousAt.tendsto.comp ((hω x).const_mul L).neg
  refine isClosed_Icc.mem_of_tendsto ((eval_dirac_limit ha hL hT x).sub hv) ?_
  filter_upwards with n
  simpa only [transform,f,eval_scale,M] using smooth_error ha hd μ hT.le hL (mesh_pos n) x

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.point_error

