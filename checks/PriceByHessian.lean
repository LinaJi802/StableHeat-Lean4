import checks.JumpByHessian
import StableHeat.Pointwise.Envelope
import StableHeat.Pointwise.Jump
import StableHeat.Pointwise.Rate

/-! Local envelope and continuity of the jump contribution from the segment estimate. -/
noncomputable section

namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}

lemma charge_envelope_hessian {l : ℝ} (hh : 0 < h) (hf : Slice f) (hg : Slice g) (hl : 0 ≤ l)
    (hb : 0 < b) (hw : b ≤ q.σ (A h x f g)) (hc : heatTest h x y ≤ C) :
    |q.charge a h x f g (y,l)| ≤ 5*ceilingCost a b C f g (y,l) := by
  have he : |minus a h x f g y*l| ≤ plus a h x f g y*l := by
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (abs_minus a hh hf hg x y) hl
  have hi := q.rem_cost_hessian (D h x f g) (A_nn hh hf.nn hg.nn x) hb hw he
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (add_nonneg (root_nonneg a (hf.nn y)) (root_nonneg a (hg.nn y)))) hl
  exact min_le_min (div_le_div_of_nonneg_right (pow_le_pow_left₀
    ((abs_nonneg _).trans he) hp 2) hb.le) hp

end StableHeat.Physical

namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}

theorem J_time_hessian (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    ContinuousAt (fun r => q.J a r x f g) h := by
  rcases (A_nn hh hf.nn hg.nn x).eq_or_lt with he|he
  · simp only [zero_all q ha hh hf hg he.symm]
    exact continuousAt_const
  have hv := q.σ_pos he
  have hb : 0 < q.σ (A h x f g)/2 := by linarith
  have hu := q.σ_lim ((av_time hf hh x).tendsto.add (av_time hg hh x).tendsto) he.le
  have hp : 0 < h/2 := by linarith
  have hw := ceilingCost_int ha hb (div_nonneg Form.Z_pos.le (sqrt_nonneg (h/2))) hf hg
  refine continuousAt_of_dominated (F := fun r => q.charge a r x f g) ?_ ?_
    (hw.const_mul 5) ?_
  · exact Eventually.of_forall fun r => (q.mcharge a measurable_const measurable_const
      (Geometric.mconst hf.meas) (Geometric.mconst hg.meas) measurable_id').aestronglyMeasurable
  · filter_upwards [le_mem_nhds (show h/2 < h by linarith),
      hu.eventually (le_mem_nhds (show q.σ (A h x f g)/2 < q.σ (A h x f g) by linarith))]
      with r hr hσ
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hl
    rw [Real.norm_eq_abs]
    exact charge_envelope_hessian q (hp.trans_le hr) hf hg hl.le hb hσ
      ((le_abs_self _).trans (heat_cap hp hr x _))
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hl
    exact charge_time q a hh hf hg he p hl.le

end StableHeat.Physical

namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

lemma J_control_hessian (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    ControlledAt h (fun r => q.J a r x f g)
      (5 * chargeCap q a (h/2) (SPDE.total f+SPDE.total g)) := by
  refine ⟨J_time_hessian q ha hh hf hg x,fun r hr => ?_⟩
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
    exact (le_abs_self _).trans (q.rem_cost_hessian (D r x f g) he.le (q.σ_pos he) le_rfl hd)

lemma rate_control_hessian (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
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
  simpa only [hf.total,hg.total] using J_control_hessian q ha hh.1 hf.slice hg.slice x

lemma priced_control_hessian (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hh : h ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) T) (hu : ∀ᵐ w ∂P, Represents (X s w) (u s w))
    (hv : ∀ᵐ w ∂P, Represents (Y s w) (v s w)) :
    ControlledAt h (fun r => priced q T P a u v s r)
      (spatialWeight.real univ * (unitCap T * (5*chargeCap q a (h/2) (2*mass μ)))) := by
  exact constant_control (F := fun r x => ratio T (s+r) x * rate q P a u v s r x) hh
    (fun _ => (mratio T measurable_const measurable_id').mul
      (mrate q P a hx.predictable hy.predictable measurable_const measurable_const measurable_id'))
    (ae_of_all _ fun x => (ratio_control hs hh.1 x).mul
      (rate_control_hessian q hx hy ha hh hs.1 hu hv x))
    (mul_nonneg (unitCap_pos T).le (chargeCap_budget q hx hy hs.1 (half_pos hh.1)).pos)

end StableHeat.Physical

#print axioms StableHeat.Physical.charge_envelope_hessian
#print axioms StableHeat.Physical.J_time_hessian
#print axioms StableHeat.Physical.J_control_hessian
#print axioms StableHeat.Physical.rate_control_hessian
#print axioms StableHeat.Physical.priced_control_hessian

