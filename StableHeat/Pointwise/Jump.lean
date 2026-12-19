import StableHeat.Pointwise.Envelope

/-! Continuity of the full stable jump integral as heat time varies. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}


lemma test_time (hh : 0 < h) (x y) : ContinuousAt (fun r => heatTest r x y) h := by
  unfold heatTest Heat.K
  have he := (sqrt_pos_of_pos hh).ne'
  fun_prop (disch := positivity)

lemma charge_time (a : ℝ) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (hb : 0 < A h x f g) (p : ℝ × ℝ) (hl : 0 ≤ p.2) :
    ContinuousAt (fun r => q.charge a r x f g p) h := by
  have h₁ := (av_time hf hh x).tendsto
  have h₂ := (av_time hg hh x).tendsto
  have hd : Tendsto (fun r => D r x f g) (𝓝 h) (𝓝 (D h x f g)) := h₁.sub h₂
  have hu : Tendsto (fun r => A r x f g) (𝓝 h) (𝓝 (A h x f g)) := h₁.add h₂
  have he : Tendsto (fun r => minus a r x f g p.1*p.2) (𝓝 h)
      (𝓝 (minus a h x f g p.1*p.2)) :=
    (((test_time hh x p.1).tendsto.mul_const _).mul_const _)
  have hj : Tendsto (fun r => plus a r x f g p.1*p.2) (𝓝 h)
      (𝓝 (plus a h x f g p.1*p.2)) :=
    (((test_time hh x p.1).tendsto.mul_const _).mul_const _)
  have hw := add_nonneg hb.le (mul_nonneg (plus_nn a hh hf hg x p.1) hl)
  exact ((q.φ_lim (hd.add he) (hu.add hj) hw).sub (q.φ_lim hd hu hb.le)).sub
    (q.grad_lim hd hu ((hd.add he).sub hd) ((hu.add hj).sub hu) hb)

lemma zero_all (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (he : A h x f g = 0) (r) : q.J a r x f g = 0 := by
  have hp := zero_lt_one.trans ha.1
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (A_zero hh hf hg he)] with p hy
  simp [Tune.charge,Tune.localRem,minus,plus,root,hy.1,hy.2,zero_rpow (by positivity : a⁻¹ ≠ 0)]

theorem J_time (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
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
    exact charge_envelope q (hp.trans_le hr) hf hg hl.le hb hσ
      ((le_abs_self _).trans (heat_cap hp hr x _))
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)] with p hl
    exact charge_time q a hh hf hg he p hl.le

end StableHeat.Physical

