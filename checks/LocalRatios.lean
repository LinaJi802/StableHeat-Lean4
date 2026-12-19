import checks.LocalPenalty

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {M B K m : ℝ} {φ : ℝ → ℝ}
namespace Patch
variable (U : Patch a h M D r x f g)
include U

lemma slope (p₀ : BB φ) (hB : ∀ y, |φ y| ≤ B) :
    |spread (zoom a r x φ) f g / D| ≤ 2*(h^(-p a)*B*M)*M := by
  have ht := U.spread_le p₀ hB
  rw [div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr U.dpos)]
  exact mul_le_mul ht U.cap (inv_nonneg.mpr U.dpos.le) ((abs_nonneg _).trans ht)

lemma heat_bound (hp : BB (move a φ)) (hB : ∀ y, |move a φ y| ≤ B) :
    |heatPart a D r x f g φ| ≤ 2*(h^(-p a)*B*M)*M := by
  have hi := U.scene.high.integral (zoom_bb hp a r x)
  have hj := U.scene.low.integral (zoom_bb hp a r x)
  have he : excess (zoom a r x (move a φ)) f g =
      (fun y => f y * zoom a r x (move a φ) y) - (fun y => g y * zoom a r x (move a φ) y) := by
    funext y; exact sub_mul _ _ _
  rw [heatPart,he,integral_sub' hi hj]
  exact U.slope hp hB

lemma normalized (H : Confining a C K) (hB : ∀ y, |carrier a (spatial a C) y| ≤ B) :
    ratio a D r x f g (spatial a C) ∈ Icc 1 (2*(h^(-p a)*B*M)*M) := by
  refine ⟨(H.normalized U.scene U.alpha U.time U.gap U.dpos).1,?_⟩
  rw [← ratio_eq U.scene U.alpha U.time H.positive.le D x]
  exact (le_abs_self _).trans (U.slope (carrier_data U.alpha H.positive.le).toBB hB)

lemma local_j :
    J a D r (infiniteTest a r x) f g ∈ Icc 0 (localCap a h M) := by
  have hV := infinite_data U.alpha U.time x
  have hb := (forces_bounded U.scene U.alpha U.time U.dpos U.cut U.scale U.clock x).1
  have hu := mul_nonneg U.time.le
    (U.scene.low.pair_nn (power_data hV (zero_le_one.trans U.alpha.1.le)).nn)
  exact ⟨J_nn U.scene U.alpha hV U.dpos U.time.le,(le_add_of_nonneg_left hu).trans hb⟩

lemma scaled_square (H : Confining a C K)
    (hb : ∀ y, |(StableHeat.F a y)^a * spatial a C y ^ 2| ≤ B) (y : ℝ) :
    (infiniteTest a r x y)^a * centered r x (spatial a C) y ≤ (h^(-p a))^a * B :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ (H.one _) (by decide : (2:ℕ) ≠ 0))
    (rpow_nonneg ((infinite_data U.alpha U.time x).nn y) a)).trans (U.square C hb y)

end Patch

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Patch.heat_bound
#print axioms StableHeat.Growth.Sampling.Patch.normalized
#print axioms StableHeat.Growth.Sampling.Patch.local_j
#print axioms StableHeat.Growth.Sampling.Patch.scaled_square

