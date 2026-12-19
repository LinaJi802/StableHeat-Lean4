import checks.DriftEnvelope

noncomputable section
namespace StableHeat.Cut.Laplace
open Set Filter Topology Real MeasureTheory ProbabilityTheory SPDE Cloud Heat Levy
open scoped ENNReal NNReal

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
open Selection
open Mix (pulse pulse_pos Bounds grid grid_pos grid_le)
variable {ε k B C η D : ℝ}
local notation "ρ₀" => ρ a (Lambda a)

theorem point_from_drift (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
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
  simpa only [transform,f,eval_scale,M] using regularized_test ha hd μ hT.le hL (mesh_pos n) x

lemma finite_gap (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hT : T ∈ Ioc (0:ℝ) 1) (hL : 0 ≤ L) (x : ℝ) :
    flat a d μ L T x ≤ transform (diracTest a L T x) μ - transform (diracTest a (2*L) T x) μ +
      mixed a d * (4 * L * Form.Z) := by
  have hL' := mul_nonneg two_pos.le hL
  have h₁ := (point_from_drift ha hd μ hT.1 hL x).1
  have h₂ := (point_from_drift ha hd μ hT.1 hL' x).2
  have hs : √T ≤ 1 := (Real.sqrt_le_one.mpr hT.2)
  have hz := Form.Z_pos
  have hm := mixed_pos ha hd
  have h₃ := mul_le_of_le_one_right (show 0 ≤ mixed a d * (4 * L * Form.Z) by positivity) hs
  rw [difference a d μ hL]
  linarith only [h₁,h₂,h₃]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.point_from_drift
#print axioms StableHeat.Cut.Laplace.finite_gap

