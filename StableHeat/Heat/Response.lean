import StableHeat.Heat.Data

/-! Linear response of the absorption equation at zero. -/
noncomputable section
namespace StableHeat.Heat
open Real Set Filter MeasureTheory Topology
variable {a t B δ : ℝ} {g : ℝ → ℝ}

namespace Data

lemma scale (h : Data g) (hd : 0 ≤ δ) : Data (fun y => δ * g y) :=
  ⟨h.toBB.scale _,fun _ => mul_nonneg hd (h.nn _)⟩

lemma propagate (h : Data g) (t) : Data (P t g) :=
  ⟨h.toBB.propagate t,P_nonneg h.nn t⟩

lemma add {f} (h : Data g) (k : Data f) : Data (fun y => g y + f y) :=
  ⟨h.toBB.add k.toBB,fun _ => add_nonneg (h.nn _) (k.nn _)⟩

lemma response_bound (h : Data g) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ)
    (hb : ∀ x, |g x| ≤ B) (ht : 0 ≤ t) (x) :
    |P t g x - functionV a (fun y => δ*g y) t x / δ| ≤ δ^(a-1) * (B^a*t) := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hp := (zero_lt_one.trans ha.1).le
  let u := functionV a (fun y => δ*g y)
  have hdg := h.scale hd.le
  have hub (y : ℝ) : |δ*g y| ≤ δ*B := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (hb y) hd.le
  have hv (r y) : |u r y ^ a| ≤ (δ*B)^a := by
    have hn := (hdg.sol ha r).nn y
    rw [abs_of_nonneg (rpow_nonneg hn a)]
    exact rpow_le_rpow hn ((le_abs_self _).trans (hdg.estimate ha hub _ _)) hp
  let J := ∫ r in Ioc 0 t, P (t-r) (fun y => u r y ^ a) x
  have hJ : |J| ≤ (δ*B)^a*t := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun r => show ‖P (t-r) (fun y => u r y ^ a) x‖ ≤ (δ*B)^a by
        rw [Real.norm_eq_abs]; exact P_bound (hv r) _ _)).trans ?_
    simp [Measure.real,volume_Ioc,ENNReal.toReal_ofReal ht]
  rw [hdg.eqn ha,P_scale]
  change |P t g x - (δ * P t g x - J)/δ| ≤ _
  rw [show P t g x - (δ * P t g x - J)/δ = J/δ by field_simp; ring,
    abs_div,abs_of_pos hd,rpow_sub_one hd.ne']
  rw [Real.mul_rpow hd.le hB] at hJ
  exact (div_le_div_of_nonneg_right hJ hd.le).trans (by ring_nf; exact le_rfl)

lemma response (h : Data g) (ha : a ∈ Ioo (1:ℝ) 2) {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0)) (ht : 0 ≤ t) (x) :
    Tendsto (fun n => functionV a (fun y => d n*g y) t x / d n) atTop (𝓝 (P t g x)) := by
  obtain ⟨B,hb⟩ := h.bound
  have hp := sub_pos.mpr ha.1
  have hv := (hl.rpow_const (Or.inr hp.le)).mul_const (B^a*t)
  rw [zero_rpow hp.ne',zero_mul] at hv
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => dist_nonneg) fun n => ?_
  rw [dist_comm,Real.dist_eq]
  exact h.response_bound ha (hd n) hb ht _

end Data
end StableHeat.Heat
