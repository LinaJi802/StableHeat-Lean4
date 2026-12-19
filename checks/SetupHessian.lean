import checks.CharacteristicHessian
import StableHeat.Weight.Transport
import StableHeat.Balance.Physical

/-! From the characteristic identity to the moving weight and the rectangle identity. -/
noncomputable section

namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

lemma transport_int_hessian (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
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
  obtain ⟨hi,he⟩ := characteristic_hessian q hx hy ha hs ht hh x
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hn _ _ hr,
    hi.const_mul (ratio T (t+h) x),?_⟩
  simp only [spatialTime,integral_const_mul,← he]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (integral_nonneg (endpoint_nn _ _ _ _ _ _)))
    (ratio_pos _ _ _).le

theorem transport_hessian (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (ht : s ≤ t) (hh : 0 < h) :
    IntegrableOn (fun r => priced q T P a u v r (t+h-r)) (Ioc s t) ∧
    score q T P X Y t h - score q T P X Y s (t+h-s) =
      ∫ r in Ioc s t, priced q T P a u v r (t+h-r) := by
  have hi := transport_int_hessian q T hx hy ha hs ht hh
  have he (r) : (∫ x, spatialTime q T P a u v (t+h) (x,r) ∂spatialWeight)
      = priced q T P a u v r (t+h-r) := by simp [priced,spatialTime]
  refine ⟨hi.integral_prod_right.congr (ae_of_all _ he),?_⟩
  have hp : 0 < t+h-s := sub_pos.mpr (ht.trans_lt (lt_add_of_pos_right t hh))
  simp_rw [← he]
  rw [← integral_prod_symm _ hi,integral_prod _ hi,score,score,← integral_sub
    (score_budget q T hx hy (hs.trans ht) hh).int (score_budget q T hx hy hs hp).int]
  apply integral_congr_ae
  filter_upwards with x
  simp only [spatialTime,integral_const_mul,← (characteristic_hessian q hx hy ha hs ht hh x).2,
    add_sub_cancel,mul_sub]

end StableHeat.Physical

namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a τ T h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

lemma setup_hessian (T) (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) :
    Balance.Transport (score q T P X Y) (priced q T P a u v) (2*mass μ) :=
  ⟨fun _ hs _ hh => ⟨score_nn _ _ _ _ _ _ _,(score_budget q T hx hy hs hh).le⟩,
    fun _ hs => mscore q T hx hy hs,
    mpriced q T P a hx.predictable hy.predictable measurable_fst measurable_snd,
    fun _ _ hh => priced_nn q P a T hx.nonneg hy.nonneg _ hh,
    fun _ hs _ ht _ hh => transport_hessian q T hx hy ha hs ht hh⟩

end StableHeat.Physical

#print axioms StableHeat.Physical.transport_int_hessian
#print axioms StableHeat.Physical.transport_hessian
#print axioms StableHeat.Physical.setup_hessian

