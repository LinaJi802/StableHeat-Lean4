import StableHeat.Statement.Density

/-! The limits in the one-point Laplace formula, with real parameters. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem heat_laplace_limit (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ z ∂spacetime, ∀ L ≥ 0,
    Tendsto (fun h => ∫ w, exp (-(L*average X z.1 h z.2 w)) ∂P)
      (𝓝[>] 0) (𝓝 (∫ w, exp (-(L*densityOn u w z)) ∂P)) := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  filter_upwards [density_limit S ha,hu.density_point] with z hz hd L hL
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hf := (heatTest_data (show 0 < h from hh) z.2).scale hL
    have hi := hu.transform_integrable hd.1.le hf.meas hf.nn
    simp only [average_eq,M]
    simpa only [transform,eval_scale] using! hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    apply ae_of_all
    intro w
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff,average_eq]
    exact neg_nonpos.mpr (mul_nonneg hL (M_nn hh _ _))
  · filter_upwards [hz] with w hw
    exact ((hw.const_mul L).neg).rexp

theorem atom_limit (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (z : ℝ × ℝ) :
    Tendsto (fun L : ℝ => ∫ w, exp (-(L*densityOn u w z)) ∂P)
      atTop (𝓝 (P.real {w | densityOn u w z = 0})) := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  let A := {w | densityOn u w z = 0}
  have hm : MeasurableSet A := measurableSet_eq_fun (hu.predictable.sample z.1 z.2) measurable_const
  rw [← integral_indicator_one hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact (density_exp_int hu hL z.1 z.2).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    apply ae_of_all
    intro w
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hL (hu.nonneg z.1 w z.2))
  · apply ae_of_all
    intro w
    have h : 0 ≤ densityOn u w z := hu.nonneg z.1 w z.2
    rcases h.eq_or_lt with hz | hp
    · simp [A,← hz]
    · rw [indicator_of_notMem (show w ∉ A from hp.ne')]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const hp))

end StableHeat.Statement
