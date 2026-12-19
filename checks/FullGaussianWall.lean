import checks.ExtensionTest
import checks.UniformExterior

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem gaussian_for_all_times (ha : a ∈ Ioo (1:ℝ) 2) (hd : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ A > 0, 2 ≤ δ*A^2/2 ∧ ∃ C > 0, ∀ b > exp 1,
    let R := A*√(log b)
    (∀ y, R ≤ |y| → plusTest a b δ y ≤ C*b⁻¹*Heat.K (1/δ) y) ∧
    ∀ v > 0, ∀ y, functionV a (plusTest a b δ) v y ≤
      C*v^(-p a)*exp (-(3/8)*(Metric.infDist y (Icc (-R) R))^2/v) +
      C*b⁻¹*Heat.K (v+1/δ) y := by
  obtain ⟨B,hB,hu⟩ := plus_envelope ha hd
  have hδ := hd.1
  have h₀ := inv_pos.mpr hδ
  have hz := Form.Z_pos
  let C := max (wall a) (B*√(2*δ⁻¹)/Form.Z)
  refine ⟨√(12*δ⁻¹),by positivity,?_,C,(wall_pos ha).trans_le (le_max_left _ _),?_⟩
  · rw [sq_sqrt (by positivity)]
    field_simp
    linarith
  intro b hb
  have hp := (exp_pos _).trans hb
  have hl := zero_le_one.trans ((lt_log_iff_exp_lt hp).mpr hb).le
  have hn := (one_le_exp_iff.mpr zero_le_one).trans hb.le
  have hs (t : ℝ) (ht : 0 ≤ t) (y : ℝ) :
      shield (1/2) (1/2) δ⁻¹ (B*√(2*δ⁻¹)/b) 0 t y ≤ C*b⁻¹*Heat.K (t+δ⁻¹) y := by
    have hh := add_pos_of_nonneg_of_pos ht h₀
    rw [normal_kernel hh,div_right_comm,div_eq_mul_inv (B*√(2*δ⁻¹)/Form.Z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (K_pos hh _).le
  dsimp only
  rw [one_div]
  constructor
  · intro y hy
    have h := launch_tail h₀ le_rfl (by positivity) hp hl hB.le (x := y) hy
    rw [mul_zero,add_zero] at h
    simpa only [zero_add] using ((hu b hn y).trans h).trans (hs 0 le_rfl y)
  intro v hv y
  have h := normalized_wall ha (plus_data ha hp.le hδ) h₀ hp hl hB.le (hu b hn) hv y
  refine h.trans ?_
  rw [add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_pos_of_pos hv _).le)
    (exp_pos _).le) (hs v hv.le y)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.gaussian_for_all_times

