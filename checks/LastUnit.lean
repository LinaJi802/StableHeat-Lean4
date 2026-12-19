import checks.MehlerDecay

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

theorem mehler_version (hf : Measurable f) (he : ⇑U =ᵐ[m] f) (z) :
    exp (-(z^2)/2) * |avg (exp (-(1/2))) (1-exp (-1)) f z| ≤ mehlerC * ‖U‖ := by
  obtain ⟨h1,_,h3,_⟩ := unit_mehler
  have h : exp (-(1/2))^2+(1-exp (-1)) = 1 := by rw [h1]; ring
  have ee : avg (exp (-(1/2))) (1-exp (-1)) U z =
      avg (exp (-(1/2))) (1-exp (-1)) f z := by
    rw [← ratio_int h3 h (Lp.stronglyMeasurable U).measurable,← ratio_int h3 h hf]
    exact integral_congr_ae (EventuallyEq.rfl.mul he)
  rw [← ee]
  exact (mehler_decay U z).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sqrt_nonneg _) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    (norm_nonneg _))

lemma last_unit (ht : 0 < T) (he : t = T/exp 1) :
    0 < t ∧ t < T ∧ √(t/T) = exp (-(1/2)) ∧ (T-t)/T = 1-exp (-1) ∧
    ∀ l : ℝ, T^l = exp l * t^l := by
  have hc : t/T = exp (-1) := by rw [he,exp_neg]; field_simp
  refine ⟨by rw [he]; positivity,he.trans_lt (div_lt_self ht
    (one_lt_exp_iff.mpr one_pos)),?_,?_,?_⟩
  · rw [hc,← unit_mehler.1,sqrt_sq (exp_pos _).le]
  · rw [sub_div,div_self ht.ne',hc]
  · intro l
    rw [he,div_rpow ht.le (exp_pos _).le,← exp_mul,one_mul]
    field_simp

end StableHeat.Gap

#print axioms StableHeat.Gap.mehler_version
#print axioms StableHeat.Gap.last_unit

