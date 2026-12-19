import StableHeat.Absorb.Point

/-! Fubini for the weighted compensator. Only the error terms are
estimated with the uniform heat-weight bound. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Set Real Filter Topology MeasureTheory SPDE Bands Physical
variable (q : Tune) {a τ T h : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

def debit (a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  q.k a h * q.sourceₛ a h u v w + 5*q.bias a h u v w + 512*q.Rₛ a h u v w
def weightedJ (T a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  ratio T (w.2.1+h) w.1 * q.Jₛ a h u v w

lemma source_scale (a) : q.δ^(1-a)*q.sourceScale a = q.scale a := by
  rw [sourceScale,← mul_assoc,← rpow_add q.dp,sub_add_cancel,rpow_one,scale,B,
    mul_rpow q.L_pos.le q.dp.le,mul_left_comm,mul_comm (q.L^tailExp a),
    mul_comm q.δ,← rpow_add_one q.dp.ne']
  unfold sourceExp tailExp
  ring_nf

omit m in
lemma debit_nn (a) (hh : 0 < h) (w : Site Ω) (hu : Slice (localDensity u w))
    (hv : Slice (localDensity v w)) :
    0 ≤ q.debit a h u v w :=
  add_nonneg (add_nonneg (mul_nonneg (q.k_pos a hh).le (q.source_nn _ hh hu.nn hv.nn _))
    (mul_nonneg (by norm_num) (q.penalty_nn _ hh _)))
      (mul_nonneg (by norm_num) (q.R_nn _ hh hu hv _))

lemma subtime (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (P : Measure Ω) [IsProbabilityMeasure P] (T) :
    ∀ᵐ w ∂zone spatialWeight P τ T, w.2.1+h ∈ Icc 0 (T+1) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (band_time P τ T)] with w hw
  exact ⟨add_nonneg (hτ.trans hw.1.le) hh.1.le,add_le_add hw.2 hh.2⟩

lemma weighted_bound (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    ∀ᵐ w ∂zone spatialWeight P τ T, q.weightedJ T a h u v w ≤
      q.k a h * spaceGap q T h u v w + unitCap T * q.debit a h u v w := by
  filter_upwards [site_slices spatialWeight hx hτ T,site_slices spatialWeight hy hτ T,
    subtime hτ hh P T] with w hu hv ht
  have he : q.Jₛ a h u v w ≤
      q.k a h * gap q h w.1 (localDensity u w) (localDensity v w) + q.debit a h u v w :=
    q.collect ha hh.1 hu.slice hv.slice w.1
  refine (mul_le_mul_of_nonneg_left he (ratio_pos T (w.2.1+h) w.1).le).trans ?_
  rw [mul_add,mul_left_comm,spaceGap]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ratio_bound ht w.1)
    (q.debit_nn a hh.1 w hu.slice hv.slice))

lemma weightedJ_int (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    Integrable (q.weightedJ T a h u v) (zone spatialWeight P τ T) := by
  have hi := q.J_int spatialWeight T hx hy ha hτ hh.1
  have hm : Measurable (q.weightedJ T a h u v) :=
    (mratio T ((measurable_fst.comp measurable_snd).add_const h) measurable_fst).mul
      (q.mJₛ a hx.predictable hy.predictable measurable_id' measurable_const)
  refine (hi.const_mul (unitCap T)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [subtime hτ hh P T,q.J_le_ae spatialWeight T hx hy ha hτ hh.1] with w ht hw
  rw [Real.norm_eq_abs,weightedJ,abs_of_nonneg (mul_nonneg (ratio_pos _ _ _).le hw.1)]
  exact mul_le_mul_of_nonneg_right (ratio_bound ht _) hw.1

lemma flux_integral (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    flux q τ T P a u v h =
      ∫ w, q.weightedJ T a h u v w ∂zone spatialWeight P τ T := by
  have hi := q.weightedJ_int hx hy ha hτ hh T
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
