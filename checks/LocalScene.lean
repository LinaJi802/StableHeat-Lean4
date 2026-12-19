import checks.LikelihoodPath

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A common localization for the remaining predictable drifts. -/
variable {M B K m : ℝ} {φ : ℝ → ℝ}

structure Patch (a h M D r x : ℝ) (f g : ℝ → ℝ) : Prop where
  scene : Scene f g
  alpha : a ∈ Ioo (1:ℝ) 2
  clock : r ∈ Icc h 2
  scale : 0 < h
  gap : D = spread (infiniteTest a r x) f g
  dpos : 0 < D
  small : D ≤ 1
  cut : max (SPDE.total f) D⁻¹ ≤ M

namespace Patch
variable (U : Patch a h M D r x f g)
include U

lemma time : 0 < r := U.scale.trans_le U.clock.1

lemma high : SPDE.total f ≤ M := (le_max_left _ _).trans U.cut

lemma low : SPDE.total g ≤ M :=
  (integral_mono_ae U.scene.low.int U.scene.high.int U.scene.order).trans U.high

lemma cap : D⁻¹ ≤ M := (le_max_right _ _).trans U.cut

lemma nonneg : 0 ≤ M := U.scene.high.pos.trans U.high

lemma pole : r^(-p a) ≤ h^(-p a) :=
  rpow_le_rpow_of_nonpos U.scale U.clock.1
    (neg_nonpos.mpr (zero_le_one.trans (one_lt_p U.alpha).le))

lemma zoomed (hb : ∀ y, |φ y| ≤ B) (y) : |zoom a r x φ y| ≤ h^(-p a)*B := by
  rw [zoom,abs_mul,abs_of_nonneg (rpow_nonneg U.time.le _)]
  exact mul_le_mul U.pole (hb _) (abs_nonneg _) (rpow_nonneg U.scale.le _)

lemma bar_le (hp : BB φ) (hb : ∀ y, |φ y| ≤ B) :
    |bar a r x g φ| ≤ h^(-p a)*B*M := by
  have h₀ := (abs_nonneg _).trans (U.zoomed hb 0)
  exact (U.scene.low.bound (zoom_bb hp _ _ _) (U.zoomed hb)).trans
    (mul_le_mul_of_nonneg_left U.low h₀)

lemma spread_le (hp : BB φ) (hb : ∀ y, |φ y| ≤ B) :
    |spread (zoom a r x φ) f g| ≤ 2*(h^(-p a)*B*M) := by
  have h₀ := (abs_nonneg _).trans (U.zoomed hb 0)
  have h₁ := (U.scene.high.bound (zoom_bb hp _ _ _) (U.zoomed hb)).trans
    (mul_le_mul_of_nonneg_left U.high h₀)
  rw [spread,two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ (U.bar_le hp hb))

end Patch

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Patch.zoomed
#print axioms StableHeat.Growth.Sampling.Patch.bar_le
#print axioms StableHeat.Growth.Sampling.Patch.spread_le

