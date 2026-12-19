import checks.GrowthViaSampling

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! At fixed h>0, localize the total mass and the reciprocal of the
gap as in the paragraph following (4.8). This controls both forces
throughout the window in the new clock, even before the integral stop. -/
variable {M : ℝ}

def poleCap (a h : ℝ) := h^(-p a) * StableHeat.F a 0

lemma pole_cap (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hr : h ≤ r) (x y) :
    infiniteTest a r x y ≤ poleCap a h := by
  have he : infiniteTest a r x y ≤ r^(-p a)*StableHeat.F a 0 := by
    simpa only [cone,sub_zero] using pole_max ha (hh.trans_le hr) x y
  exact he.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos hh hr (neg_nonpos.mpr (zero_le_one.trans (one_lt_p ha).le)))
    ((spectral.1 a ha).positive _).le)

lemma local_star (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hD : 0 < D) (hm : max (SPDE.total f) D⁻¹ ≤ M)
    (ht : r ≤ 2) (hv : Data V) (hb : ∀ y, V y ≤ C) :
    Istar a D r V f g ≤ 2*(M*(C^a*M^a)) := by
  have hp := zero_lt_one.trans ha.1
  have h₁ := (le_max_left _ _).trans hm
  have h₂ := (le_max_right _ _).trans hm
  have h₃ := S.high.pos.trans h₁
  have h₄ := (hv.nn 0).trans (hb 0)
  have he : (∫ y, star a D V f g y) ≤ SPDE.total f*(C^a*M^a) := by
    unfold SPDE.total
    rw [← integral_mul_const]
    refine integral_mono_ae (star_int S ha hv hD) (S.high.int.mul_const _) ?_
    filter_upwards [S.order] with y hy
    have hn := dx_nn S ha hv hy
    have hl := (dx_bound ha.1 (S.low.nn y) hy (hv.nn y)).trans
      (mul_le_mul (sub_le_self _ (S.low.nn y)) (rpow_le_rpow (hv.nn y) (hb y) hp.le)
        (rpow_nonneg (hv.nn y) a) (S.high.nn y))
    rw [star,div_eq_mul_inv,mul_rpow hn (inv_nonneg.mpr hD.le),← mul_assoc]
    exact mul_le_mul hl (rpow_le_rpow (inv_nonneg.mpr hD.le) h₂ hp.le)
      (rpow_nonneg (inv_nonneg.mpr hD.le) _) (mul_nonneg (S.high.nn y) (by positivity))
  have h₅ := he.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  exact (mul_le_mul_of_nonneg_left h₅ hr.le).trans (mul_le_mul_of_nonneg_right ht (by positivity))

lemma local_U (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hm : SPDE.total f ≤ M) (ht : r ≤ 2) (hv : Data V) (hb : ∀ y, V y ≤ C) :
    U a r V g ≤ 2*(M*C^a) := by
  have hp := zero_lt_one.trans ha.1
  have hu := S.high.pos.trans hm
  have hh := (hv.nn 0).trans (hb 0)
  have he : pair g (source a V) ≤ SPDE.total f*C^a := by
    unfold pair SPDE.total
    rw [← integral_mul_const]
    exact integral_mono_ae (S.low.integral (power_data hv hp.le).toBB)
      (S.high.int.mul_const _) (S.order.mono fun y hy =>
        mul_le_mul hy (rpow_le_rpow (hv.nn y) (hb y) hp.le)
          (rpow_nonneg (hv.nn y) a) (S.high.nn y))
  exact (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right hm (by positivity))) hr.le).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.pole_cap
#print axioms StableHeat.Growth.Sampling.local_star
#print axioms StableHeat.Growth.Sampling.local_U

