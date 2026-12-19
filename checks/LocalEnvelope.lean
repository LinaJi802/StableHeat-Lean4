import checks.BoundRatioDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {M B K m : ℝ} {φ : ℝ → ℝ}
namespace Patch
variable (U : Patch a h M D r x f g)
include U

lemma envelope_le (hm : m ∈ Icc 1 L)
    (hb : ∀ y, |(StableHeat.F a y)^a * spatial a C y ^ 2| ≤ B) :
    let A := centered r x (spatial a C)
    let V := infiniteTest a r x
    let Z := (h^(-p a))^a * B
    (∫ y, envelope A m y * star a D V f g y) ≤
      M * (2*(Z + (poleCap a h)^a * L^2)*M^a) := by
  let V := infiniteTest a r x
  let A := centered r x (spatial a C)
  have hv := infinite_data U.alpha U.time x
  have ha : Measurable A :=
    (spatial_smooth U.alpha C).continuous.measurable.comp
      (show Measurable (coord r x) by unfold coord; fun_prop)
  have hi := envelope_int U.scene U.alpha hv U.dpos ha (square_zoom U.alpha U.time x C) m
  let Z := (h^(-p a))^a * B
  have hp := pole_cap U.alpha U.scale U.clock.1 x
  have he (y) : (V y)^a * envelope A m y ≤ 2*(Z + (poleCap a h)^a * L^2) := by
    rw [envelope,mul_left_comm (V y ^ a) 2,mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add (U.square C hb y) ?_) (by norm_num)
    exact mul_le_mul (rpow_le_rpow (hv.nn _) (hp _) (zero_le_one.trans U.alpha.1.le))
      (pow_le_pow_left₀ (zero_le_one.trans hm.1) hm.2 2) (sq_nonneg _)
      (rpow_nonneg ((hv.nn y).trans (hp y)) _)
  have hn (y) : 0 ≤ envelope A m y := by unfold envelope; positivity
  have hz := (mul_nonneg (rpow_nonneg (hv.nn 0) a) (hn 0)).trans (he 0)
  exact U.mean_le hi (mul_nonneg hz (rpow_nonneg U.nonneg _))
    (U.scene.order.mono fun y hy => (U.major V _ (hn y) hy hv (he y)).1)

end Patch

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Patch.envelope_le

