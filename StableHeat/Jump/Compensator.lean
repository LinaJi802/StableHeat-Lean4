import StableHeat.Jump.Spatial

/-! Lemma 2.10, first inequality. The bound also proves absolute
integrability against space and the branching measure jointly. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set Filter Topology MeasureTheory SPDE Bands
variable (q : Tune) {a h x : ℝ} {f g : ℝ → ℝ}

lemma charge_budget (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Budget (Geometric.spatial a) (q.charge a h x f g)
      (512*q.S a h x f g + 512*q.error a (A h x f g)*(Both.cap a*heatPow a h*A h x f g)) := by
  have hu := A_nn hh hf.nn hg.nn x
  have hn := q.charge_nn a hh hf hg x
  rcases hu.eq_or_lt with h₀|hu
  · have hz := q.charge_zero ha.1 hh hf hg h₀.symm
    refine ⟨hn,(integrable_zero _ _ _).congr hz.symm,?_⟩
    rw [integral_congr_ae hz,q.S_zero ha.1 hh hf hg h₀.symm,← h₀]
    simp
  have hi := q.scalar_bound ha.1 hh hf hg x
  have hs : Budget volume (q.scalar a h x f g) (q.S a h x f g) := ⟨hi.nn,hi.int,le_rfl⟩
  have hw := weight_budget ha.1 hh hf hg x
  have he := q.error_nn a hu.le
  have hk := (hs.scale (by norm_num : (0:ℝ) ≤ 512)).add
    (hw.scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 512) he))
  refine Budget.prod (q.mcharge a measurable_const measurable_const (Geometric.mconst hf.meas)
    (Geometric.mconst hg.meas) measurable_id') hn hk (ae_of_all _ fun y => ?_)
  have hd := same_sign (d := D h x f g) (zero_lt_one.trans ha.1) (heat_pos hh x y).le
    (hf.nn y) (hg.nn y)
  have hj := plus_nn a hh hf hg x y
  have hb := q.mark_budget ha (D h x f g) (f y-g y) (minus a h x f g y) hu hj hd
  refine hb.bigger (add_le_add le_rfl ?_)
  linarith only [mul_le_mul_of_nonneg_right (plus_power ha hh hf hg x y) he]

theorem compensator (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    q.J a h x f g ≤ 512*q.S a h x f g +
      512*Both.cap a * heatPow a h * (A h x f g*q.error a (A h x f g)) :=
  (q.charge_budget ha hh hf hg x).le.trans_eq (by ring)

lemma split_error (ha : a ∈ Ioo (1:ℝ) 2) {w} (hw : 0 ≤ w) :
    w*q.error a w ≤ 2*q.L⁻¹*(low (2-a) q.B w + q.B*high (1-a) q.B w) := by
  rcases hw.eq_or_lt with rfl|hp
  · simp [low,high,q.B_pos.not_gt]
  refine (mul_le_mul_of_nonneg_left (q.error_bound ha hp) hp.le).trans ?_
  rcases le_or_gt w q.B with h|h
  · rw [low_eq (sub_pos.mpr ha.2) hp.le h,high,ite_eq_right (not_lt.mpr h),mul_zero,add_zero,
      show 2-a = 1-a+1 by ring,rpow_add_one hp.ne']
    linarith only [mul_le_mul_of_nonneg_right (q.slope_L hp.le)
      (mul_pos hp (rpow_pos_of_pos hp (1-a))).le]
  · rw [low,ite_eq_right (show w ∉ Ioc 0 q.B from fun hw => h.not_ge hw.2),high,
      ite_eq_left h,zero_add]
    have he : q.slope w*w ≤ q.L⁻¹*q.B :=
      (q.slope_σ hp.le).trans ((q.σ_le hp.le).trans_eq (by
        rw [B,← mul_assoc,inv_mul_cancel₀ q.L_pos.ne',one_mul]))
    linarith only [mul_le_mul_of_nonneg_right he (rpow_nonneg hp.le (1-a))]

lemma simplified (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    q.J a h x f g ≤ 512*q.S a h x f g +
      512*Both.cap a * heatPow a h * (2*q.L⁻¹*(low (2-a) q.B (A h x f g) +
        q.B*high (1-a) q.B (A h x f g))) :=
  (q.compensator ha hh hf hg x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (q.split_error ha (A_nn hh hf.nn hg.nn _))
    (mul_nonneg (mul_nonneg (by norm_num) (Both.cap_pos _).le) (heatPow_pos _ hh).le)))

end StableHeat.Jump.Tune
