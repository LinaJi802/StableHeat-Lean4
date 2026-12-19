import StableHeat.Low.Power

/-! Estimates for heat times below a fixed fraction of the cutoff,
and extraction of the integrable logarithmic density. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set Filter Topology MeasureTheory SPDE Bands Geometric
open scoped ENNReal
variable {a τ H L b h : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}
  (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

def window (P : Measure Ω) (τ a : ℝ) (hL : 1 ≤ L) (u v : Density Ω) (H h : ℝ) :=
  (atH a hL H).meanR θ T P τ a h u v

lemma mmeanR (q : Tune) (P : Measure Ω) [IsProbabilityMeasure P] (τ a)
    (hu : Predictable ℱ u) (hv : Predictable ℱ v) :
    Measurable (fun h => q.meanR θ T P τ a h u v) :=
  (q.mRₛ a hu hv measurable_snd measurable_fst).stronglyMeasurable.integral_prod_right'.measurable

lemma small_time (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ H ∈ Ioc (0:ℝ) 1, ∀ b ∈ Ioc (0:ℝ) 1,
    Budget (volume.restrict (Ioc 0 (b*H))) (window θ T P τ a hL u v H) (C*b^drain a*H) := by
  obtain ⟨C,hC,hc⟩ := R_budget θ T hx hy ha hτ
  have hd := drain_pos ha
  have hL₀ := zero_lt_one.trans_le hL
  refine ⟨C*L^(1+Qr a)/drain a,by positivity,fun r hr b hb => ?_⟩
  have hp := mul_pos hb.1 hr.1
  have he : b*r ≤ r := mul_le_of_le_one_left hr.1.le hb.2
  let t := atH a hL r
  have hm : Budget (volume.restrict (Ioc 0 (b*r))) (heatPow a) ((b*r)^drain a/drain a) :=
    ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hw => (heatPow_pos _ hw.1).le,
      heatPow_int ha hp.le,(heatPow_total ha hp.le).le⟩
  have ht := t.dp
  have hw := hm.scale (by positivity : 0 ≤ C*L^(1+Qr a)*t.δ^sourceExp a)
  refine Budget.bigger (b := C*L^(1+Qr a)*t.δ^sourceExp a*((b*r)^drain a/drain a)) ?_ ?_
  · apply hw.mono (mmeanR θ T t P τ a hx.predictable hy.predictable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
      exact t.meanR_nn θ T hx hy hτ.le hx'.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
      exact (hc t _ hx'.1 ((atH_unit ha hL ⟨hx'.1,hx'.2.trans he⟩).trans t.dB)).le
  · rw [← mul_div_assoc,mul_assoc (C*L^(1+Qr a)),atH_rate ha hL hr.1 hb.1]
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Lambda_le hl hr.1 hr.2)
      (mul_nonneg (by positivity) (rpow_nonneg hb.1.le _))) hd.le

lemma log_density (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) :
    ∃ d : ℝ → ℝ, IntegrableOn d (Ioc 0 1) ∧ (∀ h, 0 ≤ d h) ∧
      ∀ᵐ h ∂volume.restrict (Ioc (0:ℝ) 1), I θ P τ T E u v h = ENNReal.ofReal (h*d h) := by
  let r := fun h => ENNReal.ofReal h⁻¹ * I θ P τ T E u v h
  have hm : Measurable r := measurable_id'.inv.ennreal_ofReal.mul
    (mI θ P τ T ha E hx.predictable hy.predictable)
  have hi := (logarithmic θ hx hy ha E hτ T).ne
  refine ⟨fun h => (r h).toReal,integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi,
    fun _ => ENNReal.toReal_nonneg,?_⟩
  filter_upwards [ae_lt_top hm hi,ae_restrict_mem measurableSet_Ioc] with h hh ht
  rw [ENNReal.ofReal_mul ht.1.le,ENNReal.ofReal_toReal hh.ne]
  unfold r
  rw [← mul_assoc,← ENNReal.ofReal_mul ht.1.le,mul_inv_cancel₀ ht.1.ne',
    ENNReal.ofReal_one,one_mul]

end StableHeat.Jump.Tune
