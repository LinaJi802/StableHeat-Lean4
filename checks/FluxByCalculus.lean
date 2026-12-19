import checks.AverageByCalculus
import checks.HighBySlope
import StableHeat.Absorb.Weight

/-! Retain the sharp Jensen weight while using the calculus estimates
for both the local jump and the large-density region. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands Physical
variable {a h x U : ℝ} {f g : ℝ → ℝ}

namespace Tune
variable (q : Tune)

lemma high_point_direct (ha : a ∈ Ioo (1:ℝ) 2) (hu : q.B ≤ U) (x) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    coeff a s t * q.multiplier a x U (s-t) ≤
      256*q.δ^(1-a)*(q.rem x U (s-t) (s+t) + dust a q.δ (s+t)) := by
  have hn := q.rem_nn x (s-t) (q.B_pos.trans_le hu).le (add_nonneg hs ht)
  have he := dust_nn a q.dp.le (add_nonneg hs ht)
  exact (Manuscript.Details.high_by_slope q ha hu x hs ht).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 256) (rpow_nonneg q.dp.le _))
      (add_nonneg hn he))

lemma active_point_calculus (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (hu : q.B ≤ A h x f g) (y) :
    512*q.scalar a h x f g y ≤ q.k a h *
      (excess q h x f g y + heatTest h x y*dust a q.δ (f y+g y)) := by
  rw [scalar,minus_eq a hh,mul_assoc (heatTest _ _ _ ^ a)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (power_bound ha.1 hh x y)
    (q.high_point_direct ha hu (D h x f g) (hf.nn y) (hg.nn y))
      (mul_nonneg (coeff_nn _ _ _) (q.multiplier_nn _ _ _ (A_nn hh hf.nn hg.nn x)))
      (mul_nonneg (mul_nonneg (Both.cap_pos _).le (heatPow_pos _ hh).le) (heat_pos hh x y).le))
    (by norm_num : (0:ℝ) ≤ 512)).trans_eq ?_
  unfold k price excess
  ring

lemma active_calculus (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (hu : q.B ≤ A h x f g) :
    512*q.S a h x f g ≤ q.k a h * (gap q h x f g + q.source a h x f g) := by
  obtain ⟨hi,he⟩ := jensen q hh hf hg x
  have hj := q.dust_int a hh hf hg x
  rw [S,source,ite_eq_left hu,← he,← integral_add hi hj,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((q.scalar_bound ha.1 hh hf hg x).int.const_mul _)
    ((hi.add hj).const_mul _) (q.active_point_calculus ha hh hf hg hu)

lemma collect_calculus (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    q.J a h x f g ≤ q.k a h * gap q h x f g +
      (q.k a h*q.source a h x f g + 5*q.penalty a h (A h x f g) + 512*q.R a h x f g) := by
  have he : q.J a h x f g ≤ 512*q.S a h x f g + q.penalty a h (A h x f g) :=
    Manuscript.Details.simplified_calculus q ha hh hf hg x
  rcases le_total (A h x f g) q.B with hu|hu
  · linarith only [he,q.sign_bound ha hh hf hg hu,q.sign_penalty a hh (A h x f g),
      mul_nonneg (q.k_pos a hh).le (gap_nn q hh hf hg x),
      mul_nonneg (q.k_pos a hh).le (q.source_nn a hh hf.nn hg.nn x)]
  · linarith only [he,q.active_calculus ha hh hf hg hu,q.R_nn a hh hf hg x,q.penalty_nn a hh (A h x f g)]

end Tune
end StableHeat.Jump

namespace StableHeat.Jump.Tune
open Set Real Filter Topology MeasureTheory SPDE Bands Physical
variable (q : Tune) {a τ T h : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma weighted_bound_calculus (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    ∀ᵐ w ∂zone spatialWeight P τ T, q.weightedJ T a h u v w ≤
      q.k a h * spaceGap q T h u v w + unitCap T * q.debit a h u v w := by
  filter_upwards [site_slices spatialWeight hx hτ T,site_slices spatialWeight hy hτ T,
    subtime hτ hh P T] with w hu hv ht
  have he : q.Jₛ a h u v w ≤
      q.k a h * gap q h w.1 (localDensity u w) (localDensity v w) + q.debit a h u v w :=
    q.collect_calculus ha hh.1 hu.slice hv.slice w.1
  refine (mul_le_mul_of_nonneg_left he (ratio_pos T (w.2.1+h) w.1).le).trans ?_
  rw [mul_add,mul_left_comm,spaceGap]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ratio_bound ht w.1)
    (q.debit_nn a hh.1 w hu.slice hv.slice))

lemma weightedJ_int_calculus (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    Integrable (q.weightedJ T a h u v) (zone spatialWeight P τ T) := by
  have hi := q.J_int_calculus spatialWeight T hx hy ha hτ hh.1
  have hm : Measurable (q.weightedJ T a h u v) :=
    (mratio T ((measurable_fst.comp measurable_snd).add_const h) measurable_fst).mul
      (q.mJₛ a hx.predictable hy.predictable measurable_id' measurable_const)
  refine (hi.const_mul (unitCap T)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [subtime hτ hh P T,q.J_le_ae_calculus spatialWeight T hx hy ha hτ hh.1] with w ht hw
  rw [Real.norm_eq_abs,weightedJ,abs_of_nonneg (mul_nonneg (ratio_pos _ _ _).le hw.1)]
  exact mul_le_mul_of_nonneg_right (ratio_bound ht _) hw.1

lemma flux_integral_calculus (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    flux q τ T P a u v h =
      ∫ w, q.weightedJ T a h u v w ∂zone spatialWeight P τ T := by
  have hi := q.weightedJ_int_calculus hx hy ha hτ hh T
  unfold zone at *
  rw [integral_prod _ hi]
  have he : (∫ x, ∫ z, q.weightedJ T a h u v (x,z) ∂band P τ T ∂spatialWeight) =
      ∫ x, ∫ s in Ioc τ T, ratio T (s+h) x * rate q P a u v s h x ∂volume ∂spatialWeight := by
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with x hx'
    rw [Physical.band,integral_prod _ hx']
    simp only [weightedJ,Jₛ,localDensity,integral_const_mul,rate]
  unfold Physical.band at he
  rw [he]
  have hj : Integrable (fun p : ℝ × ℝ => ratio T (p.2+h) p.1 * rate q P a u v p.2 h p.1)
      (spatialWeight.prod (volume.restrict (Ioc τ T))) := by
    have hk := hi
    rw [← (measurePreserving_prodAssoc _ _ _).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding] at hk
    have assoc (z : (ℝ × ℝ) × Ω) : MeasurableEquiv.prodAssoc z = (z.1.1,z.1.2,z.2) := rfl
    simpa only [Function.comp_apply,assoc,weightedJ,Jₛ,localDensity,
      integral_const_mul,rate] using hk.integral_prod_left
  exact (integral_prod_symm _ hj).symm.trans (integral_prod _ hj)

end StableHeat.Jump.Tune


#print axioms StableHeat.Jump.Tune.high_point_direct
#print axioms StableHeat.Jump.Tune.active_point_calculus
#print axioms StableHeat.Jump.Tune.active_calculus
#print axioms StableHeat.Jump.Tune.collect_calculus
#print axioms StableHeat.Jump.Tune.weighted_bound_calculus
#print axioms StableHeat.Jump.Tune.weightedJ_int_calculus
#print axioms StableHeat.Jump.Tune.flux_integral_calculus

