import StableHeat.Weight.Endpoint

/-! Transport after multiplication by the backward spatial weight.
On a characteristic the weight is constant in physical time. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

lemma rate_nn (P : Measure Ω) (a) (hu : ∀ s ω y, 0 ≤ u s ω y) (hv : ∀ s ω y, 0 ≤ v s ω y)
    (s) (hh : 0 < h) (x) : 0 ≤ rate q P a u v s h x := by
  apply integral_nonneg
  intro ω
  apply integral_nonneg_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hp
  have hn := A_nn hh (hu s ω) (hv s ω) x
  exact q.rem_nn _ _ hn (add_nonneg hn (mul_nonneg
    (mul_nonneg (heat_pos hh _ _).le (add_nonneg (Dynkin.root_nonneg a (hu _ _ _))
      (Dynkin.root_nonneg a (hv _ _ _)))) hp.le))

def spatialTime (T : ℝ) (P : Measure Ω) (a : ℝ) (u v : Density Ω) (b : ℝ) (z : ℝ × ℝ) :=
  ratio T b z.1 * rate q P a u v z.2 (b-z.2) z.1

lemma transport_int (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) :
    Integrable (spatialTime q T P a u v (t+h))
      (spatialWeight.prod (volume.restrict (Ioc s t))) := by
  have hm : Measurable (spatialTime q T P a u v (t+h)) :=
    (mratio T measurable_const measurable_fst).mul
      (mrate q P a hx.predictable hy.predictable measurable_snd
        (measurable_const.sub measurable_snd) measurable_fst)
  have hn (x r) (hr : r ∈ Ioc s t) : 0 ≤ spatialTime q T P a u v (t+h) (x,r) :=
    mul_nonneg (ratio_pos _ _ _).le
      (rate_nn q P a hx.nonneg hy.nonneg _ (sub_pos.mpr (hr.2.trans_lt (lt_add_of_pos_right t hh))) x)
  have hp : 0 ≤ᵐ[spatialWeight.prod (volume.restrict (Ioc s t))] spatialTime q T P a u v (t+h) :=
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono fun _ hr =>
      hn _ _ hr
  refine (Budget.prod hm hp (score_budget q T hx hy (hs.trans ht) hh) (ae_of_all _ fun x => ?_)).int
  obtain ⟨hi,he⟩ := characteristic q hx hy ha hs ht hh x
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hn _ _ hr,
    hi.const_mul (ratio T (t+h) x),?_⟩
  simp only [spatialTime,integral_const_mul,← he]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (integral_nonneg (endpoint_nn _ _ _ _ _ _)))
    (ratio_pos _ _ _).le

theorem transport (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) :
    IntegrableOn (fun r => priced q T P a u v r (t+h-r)) (Ioc s t) ∧
    score q T P X Y t h - score q T P X Y s (t+h-s) =
      ∫ r in Ioc s t, priced q T P a u v r (t+h-r) := by
  have hi := transport_int q T hx hy ha hs ht hh
  have he (r) : (∫ x, spatialTime q T P a u v (t+h) (x,r) ∂spatialWeight)
      = priced q T P a u v r (t+h-r) := by simp [priced,spatialTime]
  refine ⟨hi.integral_prod_right.congr (ae_of_all _ he),?_⟩
  have hp : 0 < t+h-s := sub_pos.mpr (ht.trans_lt (lt_add_of_pos_right t hh))
  simp_rw [← he]
  rw [← integral_prod_symm _ hi,integral_prod _ hi,score,score,← integral_sub
    (score_budget q T hx hy (hs.trans ht) hh).int (score_budget q T hx hy hs hp).int]
  apply integral_congr_ae
  filter_upwards with x
  simp only [spatialTime,integral_const_mul,← (characteristic q hx hy ha hs ht hh x).2,
    add_sub_cancel,mul_sub]

end StableHeat.Physical
