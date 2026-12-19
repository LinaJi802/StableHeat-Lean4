import checks.OldLower

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {M B K m : ℝ} {φ : ℝ → ℝ}
namespace Patch
variable (U : Patch a h M D r x f g)
include U

lemma major (U' A : ℝ → ℝ) (hA : 0 ≤ A y) (hy : g y ≤ f y)
    (hv : Data U') (hc : (U' y)^a * A y ≤ B) :
    A y * star a D U' f g y ≤ f y*(B*M^a) ∧
    A y * psi a D U' f g y ≤ f y*(B*M) := by
  have ha := zero_lt_one.trans U.alpha.1
  have hf := U.scene.high.nn y
  have hg := U.scene.low.nn y
  have hh := hv.nn y
  have hd := U.dpos
  have hu := U.nonneg
  have ht := dx_nn U.scene U.alpha hv hy
  have hB := (mul_nonneg (rpow_nonneg hh a) hA).trans hc
  have h₁ : A y * dx a U' f g y ^ a ≤ f y * B := by
    have he := (dx_bound U.alpha.1 hg hy hh).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ hg) (rpow_nonneg hh _))
    refine (mul_le_mul_of_nonneg_left he hA).trans ?_
    rw [mul_left_comm,mul_comm (A y)]
    exact mul_le_mul_of_nonneg_left hc hf
  constructor
  · rw [star,div_eq_mul_inv,mul_rpow ht (inv_nonneg.mpr hd.le),← mul_assoc,← mul_assoc (f y)]
    exact mul_le_mul h₁ (rpow_le_rpow (by positivity) U.cap ha.le) (by positivity) (by positivity)
  · rw [psi,excess,source,div_eq_mul_inv,← mul_assoc,← mul_assoc (f y),mul_left_comm (A y),
      mul_comm (A y)]
    exact mul_le_mul (mul_le_mul (sub_le_self _ hg) hc (by positivity) hf)
      U.cap (by positivity) (by positivity)

lemma mean_le {V : ℝ → ℝ} (hi : Integrable V) (hs : 0 ≤ B)
    (he : ∀ᵐ y ∂volume, V y ≤ f y * B) :
    (∫ y, V y) ≤ M*B := by
  refine (integral_mono_ae hi (U.scene.high.int.mul_const _) he).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right U.high hs

lemma square (C : ℝ) (hb : ∀ y, |(StableHeat.F a y)^a * spatial a C y ^ 2| ≤ B) (y : ℝ) :
    (infiniteTest a r x y)^a * centered r x (spatial a C) y ^ 2 ≤ (h^(-p a))^a * B := by
  have hf := ((spectral.1 a U.alpha).positive (coord r x y)).le
  rw [infiniteTest,mul_rpow (rpow_nonneg U.time.le _)
    ((spectral.1 a U.alpha).positive _).le,mul_assoc]
  exact mul_le_mul (rpow_le_rpow (rpow_nonneg U.time.le _) U.pole
    (zero_le_one.trans U.alpha.1.le)) (le_trans (le_abs_self _) (hb _))
      (mul_nonneg (rpow_nonneg hf _) (sq_nonneg _))
      (rpow_nonneg (rpow_nonneg U.scale.le _) _)

end Patch

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Patch.major
#print axioms StableHeat.Growth.Sampling.Patch.mean_le
#print axioms StableHeat.Growth.Sampling.Patch.square

