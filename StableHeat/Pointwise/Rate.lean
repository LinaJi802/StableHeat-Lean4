import StableHeat.Pointwise.Average

/-! Uniform domination and continuity of the jump rate, the weighted rate, and the time integral of that rate. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}


lemma J_control (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    ControlledAt h (fun r => q.J a r x f g)
      (5 * chargeCap q a (h/2) (SPDE.total f+SPDE.total g)) := by
  refine ⟨J_time q ha hh hf hg x,fun r hr => ?_⟩
  have hp := half_pos hh
  have hu := hp.trans_le hr.1
  have hk := (toll_cap q ha hp hr.1 hf hg x).scale (by norm_num : (0:ℝ) ≤ 5)
  rw [abs_of_nonneg (q.J_nn a hu hf hg x)]
  rcases (A_nn hu hf.nn hg.nn x).eq_or_lt with he|he
  · rw [zero_all q ha hu hf hg he.symm]
    exact hk.pos
  · refine (integral_mono_of_nonneg (q.charge_nn a hu hf hg x) hk.int ?_).trans hk.le
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hl
    have hd : |minus a r x f g p.1*p.2| ≤ plus a r x f g p.1*p.2 := by
      rw [abs_mul,abs_of_nonneg hl.le]
      exact mul_le_mul_of_nonneg_right (abs_minus a hu hf hg x p.1) hl.le
    exact (le_abs_self _).trans (q.rem_cost (D r x f g) he.le (q.σ_pos he) le_rfl hd)

lemma chargeCap_budget (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) :
    Budget P (fun w => 5*chargeCap q a h (mass (X s w)+mass (Y s w)))
      (5*chargeCap q a h (2*mass μ)) := by
  have hp := heatPow_pos a hh
  have hb := Form.Z_pos
  have hd := q.dp
  have hu := Both.cap_pos a
  have hc := Budget.constant P (cutoffCost_pos q a).le
  rw [probReal_univ,one_mul] at hc
  have hi := ((mass_pair hx hy hs).scale (by positivity : 0 ≤ Form.Z/√h)).scale
    (by positivity : 0 ≤ (q.δ/2)^(1-a))
  exact ((hc.add hi).scale (by positivity : 0 ≤ 64 * Both.cap a * heatPow a h)).scale
    (by norm_num)

lemma rate_control (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hh : h ∈ Ioo (0:ℝ) 1)
    (hs : 0 ≤ s) (hu : ∀ᵐ w ∂P, Represents (X s w) (u s w))
    (hv : ∀ᵐ w ∂P, Represents (Y s w) (v s w)) (x) :
    ControlledAt h (fun r => rate q P a u v s r x)
      (5*chargeCap q a (h/2) (2*mass μ)) := by
  refine average_control (F := fun r w => q.J a r x (u s w) (v s w)) hh
    (fun r => q.mJ a measurable_const measurable_const
      (Geometric.mdensity hx.predictable measurable_const measurable_id')
      (Geometric.mdensity hy.predictable measurable_const measurable_id'))
    ?_ (chargeCap_budget q hx hy hs (half_pos hh.1))
  filter_upwards [hu,hv] with w hf hg
  simpa only [hf.total,hg.total] using J_control q ha hh.1 hf.slice hg.slice x

lemma priced_control (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hh : h ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) T) (hu : ∀ᵐ w ∂P, Represents (X s w) (u s w))
    (hv : ∀ᵐ w ∂P, Represents (Y s w) (v s w)) :
    ControlledAt h (fun r => priced q T P a u v s r)
      (spatialWeight.real univ * (unitCap T * (5*chargeCap q a (h/2) (2*mass μ)))) := by
  exact constant_control (F := fun r x => ratio T (s+r) x * rate q P a u v s r x) hh
    (fun _ => (mratio T measurable_const measurable_id').mul
      (mrate q P a hx.predictable hy.predictable measurable_const measurable_const measurable_id'))
    (ae_of_all _ fun x => (ratio_control hs hh.1 x).mul
      (rate_control q hx hy ha hh hs.1 hu hv x))
    (mul_nonneg (unitCap_pos T).le (chargeCap_budget q hx hy hs.1 (half_pos hh.1)).pos)

lemma flux_time (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (T) (hh : h ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (flux q τ T P a u v) h := by
  have hb := (chargeCap_budget q hx hy hτ (half_pos hh.1)).pos
  refine (constant_control (m := volume.restrict (Ioc τ T))
    (F := fun r s => priced q T P a u v s r) hh (fun _ =>
      mpriced q T P a hx.predictable hy.predictable measurable_id' measurable_const)
    ?_ (mul_nonneg (measureReal_nonneg (μ := spatialWeight) (s := univ))
      (mul_nonneg (unitCap_pos T).le hb))).cont
  filter_upwards [Measure.ae_ae_of_ae_prod (time_slices hx hτ T),
    Measure.ae_ae_of_ae_prod (time_slices hy hτ T),ae_restrict_mem measurableSet_Ioc] with s hu hv hs
  exact priced_control q hx hy ha hh ⟨hτ.trans hs.1.le,hs.2⟩ hu hv

end StableHeat.Physical

