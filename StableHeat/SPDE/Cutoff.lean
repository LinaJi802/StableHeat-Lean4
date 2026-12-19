import StableHeat.SPDE.Evaluation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth spatial cutoffs converging to one. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Filter Topology

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def cutoff (R x : ℝ) := bump (x/R)

lemma bump_test : Test bump := ⟨bump.contDiff,bump.hasCompactSupport⟩

lemma cutoff_test {R : ℝ} (hr : 0 < R) : Test (cutoff R) := by
  refine ⟨bump.contDiff.comp (contDiff_id.div_const R),?_⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2*R)) (b := 2*R)) fun x hx => ?_
  apply bump.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hr,le_div_iff₀ hr]
  change 2*R ≤ |x|
  exact le_of_not_ge fun h => hx (abs_le.mp h)

lemma cutoff_nn (R x : ℝ) : 0 ≤ cutoff R x := bump.nonneg
lemma cutoff_le (R x : ℝ) : cutoff R x ≤ 1 := bump.le_one

lemma cutoff_one {R x : ℝ} (hr : 0 < R) (hx : |x| ≤ R) : cutoff R x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos hr]
  exact (div_le_one hr).mpr hx

lemma cutoff_lap (R x : ℝ) :
    lap (cutoff R) x = lap bump (x/R) / R^2 := by
  have hd := contDiff_infty_iff_deriv.mp bump_test.1
  have e : deriv (cutoff R) = fun y => deriv bump (y/R) * (1/R) := by
    ext y
    exact ((hd.1 _).hasDerivAt.comp y ((hasDerivAt_id' y).div_const R)).deriv
  have hh := (((contDiff_infty_iff_deriv.mp hd.2).1 (x/R)).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const R)).mul_const (1/R)
  rw [lap,e,show (fun y => deriv bump (y/R) * (1/R)) =
    (fun y => (deriv bump ∘ (fun z => z/R)) y * (1/R)) by rfl,hh.deriv,lap]
  ring

lemma cutoff_bound : ∃ C ≥ 0, ∀ R > (0:ℝ), ∀ x, |lap (cutoff R) x| ≤ C / R^2 := by
  obtain ⟨C,hC,h⟩ := bump_test.lap_bound
  refine ⟨C,hC, fun R _ x => ?_⟩
  rw [cutoff_lap,abs_div,abs_of_nonneg (sq_nonneg R)]
  exact div_le_div_of_nonneg_right (h _) (sq_nonneg _)

lemma cutoff_eval_le (μ : State) (R) : eval μ (cutoff R) ≤ mass μ := by
  rw [← eval_one]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => cutoff_nn _ _)
    (integrable_const _) (ae_of_all _ fun _ => cutoff_le _ _)

lemma cutoff_limit (μ : State) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hp : ∀ n, 0 < R n) :
    Tendsto (fun n => eval μ (cutoff (R n))) atTop (𝓝 (mass μ)) := by
  rw [← eval_one]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (cutoff_test (hp n)).meas.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (cutoff_nn _ _)]
    exact cutoff_le _ _
  · apply tendsto_const_nhds.congr'
    filter_upwards [hR.eventually (eventually_ge_atTop |x|)] with n hn
    exact (cutoff_one (hp n) hn).symm

end StableHeat.SPDE
