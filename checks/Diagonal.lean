import checks.MehlerSquared

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form
variable {a b c d q r l t s T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {U V : GaussianSpace}

lemma ratio_mem (hb : 0 < b) (q z) : MemLp (ratio q b z) 2 m := by
  refine MemLp.of_bound (ratio_meas ..).aestronglyMeasurable (1/√b * exp (|z|^2/2)) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (ratio_nn ..)]
  exact ratio_bd q y hb le_rfl

theorem avg_schwarz (hb : 0 < b) (he : q^2+b = 1) (hq : 0 ≤ q) (U : GaussianSpace) (z) :
    |avg q b U z|^2 ≤ ratio (q^2) (1-(q^2)^2) z z * ‖U‖^2 := by
  have h := ratio_mem hb q z
  have e := pairing_ae (h.coeFn_toLp) (ae_eq_refl U)
  rw [dot,ratio_int hb he (Lp.stronglyMeasurable U).measurable] at e
  rw [← e, ← ratio_square hb he hq, ← norm_ae h.coeFn_toLp,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem diagonal_kernel (hr : 0 ≤ r) (hb : 0 < 1-r^2) (z : ℝ) :
    ratio r (1-r^2) z z = 1 / √(1-r^2) * exp (r*z^2/(1+r)) := by
  unfold ratio
  congr 2
  field_simp
  ring

end StableHeat.Gap

#print axioms StableHeat.Gap.avg_schwarz
#print axioms StableHeat.Gap.diagonal_kernel

