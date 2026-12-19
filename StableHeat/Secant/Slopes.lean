import StableHeat.Motion.Gauge

/-! Positive difference quotients for the singular Laplace transform. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


def chord (a x y r : ℝ) := a * (x+r*(y-x))^(a-1)
def slope (a x y : ℝ) := ∫ r in (0:ℝ)..1, chord a x y r

lemma chord_int (ha : a ∈ Ioo (1:ℝ) 2) (x y) :
    IntervalIntegrable (chord a x y) volume 0 1 := by
  have hc : Continuous (chord a x y) := continuous_const.mul
    ((continuous_const.add (continuous_id'.mul continuous_const)).rpow_const
      (fun _ => .inr (sub_nonneg.mpr ha.1.le)))
  exact hc.intervalIntegrable _ _

lemma slope_id (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (hy : x ≤ y) :
    slope a x y * (y-x) = y^a-x^a := by
  rcases hy.eq_or_lt with e|e
  · simp [e]
  have hc : Continuous (fun r => (x+r*(y-x))^a) :=
    (continuous_const.add (continuous_id'.mul continuous_const)).rpow_const
      (fun _ => .inr (zero_lt_one.trans ha.1).le)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one' ℝ)
    hc.continuousOn (f' := fun r => chord a x y r*(y-x)) (fun r hr => by
      have hp := add_pos_of_nonneg_of_pos hx (mul_pos hr.1 (sub_pos.mpr e))
      apply ((((hasDerivAt_id' r).mul_const (y-x)).const_add x).rpow_const
        (p := a) (.inl hp.ne')).congr_deriv
      unfold chord; ring)
    ((chord_int ha x y).mul_const _)
  simpa only [slope,intervalIntegral.integral_mul_const,zero_mul,one_mul,add_zero,add_sub_cancel] using he

lemma slope_self (a x) : slope a x x = a*x^(a-1) := by simp [slope,chord]

lemma slope_mono {x' y' : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x ≤ x') (h₂ : y ≤ y') : slope a x y ≤ slope a x' y' := by
  apply intervalIntegral.integral_mono_on zero_le_one (chord_int ha _ _) (chord_int ha _ _)
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans ha.1).le
  apply rpow_le_rpow _ _ (sub_nonneg.mpr ha.1.le)
  · linarith only [mul_nonneg (sub_nonneg.mpr hr.2) hx,mul_nonneg hr.1 hy]
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_left h₂ hr.1]

lemma slope_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (hy : x ≤ y) :
    a*x^(a-1) ≤ slope a x y ∧ slope a x y ≤ a*y^(a-1) := by
  rw [← slope_self,← slope_self]
  exact ⟨slope_mono ha hx hx le_rfl hy,slope_mono ha hx (hx.trans hy) hy le_rfl⟩

lemma slope_cost {x' y' : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x ≤ x') (h₂ : y ≤ y') (h₃ : x'-x ≤ D) (h₄ : y'-y ≤ D) :
    slope a x' y' - slope a x y ≤ a*D^(a-1) := by
  unfold slope
  rw [← intervalIntegral.integral_sub (chord_int ha _ _) (chord_int ha _ _)]
  have hh := intervalIntegral.integral_mono_on zero_le_one
    ((chord_int ha x' y').sub (chord_int ha x y))
    (intervalIntegrable_const (c := a*D^(a-1))) (fun r hr => by
      have hn : 0 ≤ x+r*(y-x) := by
        linarith only [mul_nonneg (sub_nonneg.mpr hr.2) hx,mul_nonneg hr.1 hy]
      have he : x+r*(y-x) ≤ x'+r*(y'-x') := by
        linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr.2),
          mul_le_mul_of_nonneg_left h₂ hr.1]
      have hl : x'+r*(y'-x') - (x+r*(y-x)) ≤ D := by
        linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hr.2),
          mul_le_mul_of_nonneg_left h₄ hr.1]
      simp only [chord,← mul_sub]
      exact mul_le_mul_of_nonneg_left ((diff_power ha hn he).trans
        (rpow_le_rpow (sub_nonneg.mpr he) hl (sub_nonneg.mpr ha.1.le)))
          (zero_lt_one.trans ha.1).le)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul,Pi.sub_apply] using hh

end StableHeat.Mix
