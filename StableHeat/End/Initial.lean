import StableHeat.End.Early

/-! Estimate the value at a short time uniformly over all positive extra
heat times in the backward-weight region. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Heat Bands Jump
variable (q : Tune) {a h s T τ : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

def bill (a T : ℝ) (μ : State) :=
  cutoffCost q a * size T + (q.δ/2)^(1-a) * (2*mass μ)
def earlyCost (a T : ℝ) (μ : State) := 320*Both.cap a * bill q a T μ

lemma early_nn (a T μ) : 0 ≤ earlyCost q a T μ := by
  have := q.dp
  exact mul_nonneg (mul_nonneg (by norm_num) (Both.cap_pos _).le)
    (add_nonneg (mul_nonneg (cutoffCost_pos _ _).le (size_nn _))
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mass_nn _))))

lemma ratio_budget (hs : s ∈ Icc 0 (T+1)) : Budget spatialWeight (ratio T s) (size T) :=
  ((Budget.constant spatialWeight (unitCap_pos T).le).mono (mratio T measurable_const measurable_id')
    (ae_of_all _ fun _ => (ratio_pos _ _ _).le) (ae_of_all _ (ratio_bound hs))).bigger
      (mul_comm _ _).le

lemma early_price (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hf : atTime P X u s) (hg : atTime P Y v s) (hh : 0 < h) (ht : s+h ≤ T+1) :
    priced q T P a u v s h ≤ earlyCost q a T μ * heatPow a h := by
  have hp := add_pos_of_nonneg_of_pos hs hh
  have hk := q.dp
  obtain ⟨h₁,h₂⟩ := state_slice hp μ
  have hb := slice_budget h₁ T (s+h)
  rw [h₂] at hb
  have hi := (ratio_budget ⟨hp.le,ht⟩).scale (cutoffCost_pos q a).le
  have hj := (hb.scale (by norm_num : (0:ℝ) ≤ 2)).scale (by positivity : 0 ≤ (q.δ/2)^(1-a))
  have he := (hi.add hj).scale (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 320)
    (Both.cap_pos a).le) (heatPow_pos a hh).le)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (ratio_pos _ _ _).le
    (rate_nn q P a hx.nonneg hy.nonneg s hh x)) he.int ?_).trans (he.le.trans_eq ?_)
  · filter_upwards with x
    refine (mul_le_mul_of_nonneg_left (early_point q hx hy ha hs hf hg hh x)
      (ratio_pos T (s+h) x).le).trans_eq ?_
    ring
  · unfold earlyCost bill; ring

omit [IsProbabilityMeasure P] in
lemma origin (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (hh : 0 < h) :
    score q T P X Y 0 h = 0 := by
  have he (x : ℝ) : reward q P X Y 0 h x = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ (μ := P))
    filter_upwards [hx.initial,hy.initial] with ω hu hv
    simp only [endpoint,amount,heat,hu,hv,sub_self]
    exact q.φ_zero _ (add_nonneg (M_nn hh _ _) (M_nn hh _ _))
  simp [score,he]

lemma reflected_int (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ τ) :
    IntegrableOn (fun r => heatPow a (τ-r)) (Ioc 0 τ) := by
  have h := (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (heatPow_int ha ht)).comp_sub_left τ).symm
  rw [sub_self,sub_zero] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h

lemma early_score (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hτ : 0 < τ) (hh : 0 < h) (ht : τ+h ≤ T+1) :
    score q T P X Y τ h ≤ earlyCost q a T μ * (τ^drain a / drain a) := by
  obtain ⟨hi,he⟩ := transport q T hx hy ha (le_refl 0) hτ.le hh
  rw [sub_zero,origin q T hx hy (add_pos hτ hh),sub_zero] at he
  rw [he]
  refine (integral_mono_ae hi ((reflected_int ha hτ.le).const_mul (earlyCost q a T μ)) ?_).trans_eq ?_
  · have hs : ∀ᵐ r ∂volume.restrict (Ioc 0 τ), r ∈ Ioo 0 τ := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hs,Measure.ae_ae_of_ae_prod (time_slices hx le_rfl τ),
      Measure.ae_ae_of_ae_prod (time_slices hy le_rfl τ)] with r hr hu hv
    have hp := sub_pos.mpr hr.2
    have hl : τ-r ≤ τ+h-r := by linarith
    exact (early_price q hx hy ha hr.1.le hu hv (hp.trans_le hl) (T := T) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp hl (by linarith [ha.1] : (1-a)/2 ≤ 0))
        (early_nn _ _ _ _))
  · rw [integral_const_mul,← intervalIntegral.integral_of_le hτ.le,intervalIntegral.integral_comp_sub_left,
      sub_self,sub_zero,intervalIntegral.integral_of_le hτ.le,heatPow_total ha hτ.le]

end StableHeat.Physical
