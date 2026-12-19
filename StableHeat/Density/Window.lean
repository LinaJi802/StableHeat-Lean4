import StableHeat.Density.Weighted

/-! Turning the difference of two Laplace transforms into a probability
bound on a dyadic interval. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat Poisson
variable {a h b t c r L D : ℝ}

def win := exp (-(1/2)) * (1-exp (-(1/4)))
lemma win_pos : 0 < win := mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))

lemma window_lower (hb : 0 < b) (hl : 0 ≤ L) (hle : L*b ≤ 1/2)
    (hr : r ∈ Ioc (b/2) b) :
    win ≤ exp (-(L*r)) - exp (-(b⁻¹*r)) := by
  have h₁ := (mul_le_mul_of_nonneg_left hr.2 hl).trans hle
  have h₂ : 1/2 ≤ (b⁻¹-L)*b := by rw [sub_mul,inv_mul_cancel₀ hb.ne']; linarith
  have h₃ := nonneg_of_mul_nonneg_left ((show (0:ℝ) ≤ 1/2 by norm_num).trans h₂) hb
  have h₄ : 1/4 ≤ (b⁻¹-L)*r := by
    linarith only [h₂,mul_le_mul_of_nonneg_left hr.1.le h₃]
  have he : exp (-(L*r)) * (1-exp (-((b⁻¹-L)*r))) =
      exp (-(L*r)) - exp (-(b⁻¹*r)) := by
    rw [mul_sub,mul_one,← exp_add,show -(L*r) + -((b⁻¹-L)*r) = -(b⁻¹*r) by ring]
  rw [← he]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg h₁))
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h₄)) _)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))) (exp_pos _).le

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω} {μ : State}

lemma coeff_le (hb : 0 < b) (hle : L*b ≤ 1/2) : L ≤ b⁻¹ := by
  rw [← one_div,le_div_iff₀ hb]
  exact hle.trans (by norm_num)

lemma Solution.window (hX : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (ht : 0 ≤ t) (hh : 0 < h) (hb : 0 < b) (hl : 0 ≤ L)
    (hle : L*b ≤ 1/2) (x : ℝ)
    (hD : ∀ z, delta a (fun y => L*heatTest h x y)
      (fun y => b⁻¹*heatTest h x y) t z ≤ D) :
    P.real {ω | M h x (X t ω) ∈ Ioc (b/2) b} * win ≤ D * mass μ := by
  let A := {ω | M h x (X t ω) ∈ Ioc (b/2) b}
  have hf := (heatTest_data hh x).scale hl
  have hg := (heatTest_data hh x).scale (inv_pos.mpr hb).le
  have he (y) := mul_le_mul_of_nonneg_right (coeff_le hb hle) ((heatTest_data hh x).nn y)
  apply le_trans _ (hX.laplace_gap ha hf hg he ht hD)
  have hA : MeasurableSet A := ((eval_meas_nn (heatTest_data hh x).meas (heatTest_data hh x).nn).comp
    ((hX.adapted _ ht).mono (ℱ.le _) le_rfl)) measurableSet_Ioc
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hA]
  refine integral_mono ((integrable_const _).indicator hA)
    ((hX.transform_integrable ht hf.meas hf.nn).sub (hX.transform_integrable ht hg.meas hg.nn)) ?_
  intro ω
  dsimp only
  by_cases hw : ω ∈ A
  · rw [indicator_of_mem hw,transform,transform,eval_scale,eval_scale]
    exact window_lower hb hl hle hw
  · rw [indicator_of_notMem hw]
    exact sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (integral_mono hf.integrable hg.integrable he)))

end StableHeat.SPDE
