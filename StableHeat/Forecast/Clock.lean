import StableHeat.Joint.Continuity

/-! Measurably select a strictly earlier rational time with prescribed uniform prediction error. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


namespace Clock
open scoped Classical

def rate (j : ℕ) : ℝ := (2⁻¹ : ℝ)^j
lemma rate_pos (j) : 0 < rate j := by unfold rate; positivity
lemma rate_cap (j) : ENNReal.ofReal (rate j) = dime j := by
  rw [rate,dime,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num
lemma rate_zero : Tendsto rate atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def moment (i : ℕ) : ℝ := max (((exists_surjective_nat ℚ).choose i : ℚ) : ℝ) 0
lemma moment_nn (i) : 0 ≤ moment i := le_max_right _ _
def ready (a : ℝ) (μ : State) (j : ℕ) (t : ℝ) (i : ℕ) :=
  t ≤ 0 ∨ (moment i < t ∧ t - moment i < rate j ∧
    Cut.allowance (rate j / 8) (Cut.spread a μ t (t-moment i)) ≤ rate j)

lemma mready (a μ j i) : MeasurableSet {t | ready a μ j t i} := by
  have hm : Measurable (fun t => Cut.allowance (rate j / 8) (Cut.spread a μ t (t-moment i))) := by
    unfold Cut.allowance Cut.spread Cut.ceiling
    fun_prop
  exact (measurableSet_Iic (a := (0:ℝ))).union ((measurableSet_Ioi (a := moment i)).inter
    ((measurableSet_lt (measurable_id'.sub (measurable_const (a := moment i)))
      (measurable_const (a := rate j))).inter (measurableSet_le hm measurable_const)))

lemma possible (ha : a ∈ Ioo (1:ℝ) 2) (μ j t) : ∃ i, ready a μ j t i := by
  by_cases ht : 0 < t
  · obtain ⟨u,_,hu,h⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
      (fun _ _ h => Rat.cast_le.mpr h) t
    have hv := h.const_sub t
    rw [sub_self] at hv
    obtain ⟨k,hk,hk',hk''⟩ := ((h.eventually (lt_mem_nhds ht)).and
      ((hv.eventually (gt_mem_nhds (rate_pos j))).and
        (allowance_small ((Cut.spread_zero ha μ t).comp hv) (rate_pos j)))).exists
    obtain ⟨i,hi⟩ := (exists_surjective_nat ℚ).choose_spec (u k)
    refine ⟨i,Or.inr ?_⟩
    rw [moment,hi,max_eq_left (show 0 ≤ (u k:ℝ) from le_of_lt hk)]
    exact ⟨hu k,hk',hk''⟩
  · exact ⟨0,Or.inl (le_of_not_gt ht)⟩

def index (ha : a ∈ Ioo (1:ℝ) 2) (μ j t) := Nat.find (possible ha μ j t)
def past (ha : a ∈ Ioo (1:ℝ) 2) (μ j t) := moment (index ha μ j t)

variable (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (j : ℕ)

lemma mindex : Measurable (index ha μ j) :=
  measurable_find (possible ha μ j) (mready _ _ _)
lemma mpast : Measurable (past ha μ j) :=
  (Measurable.of_discrete (f := moment)).comp (mindex _ _ _)
lemma past_nn (t) : 0 ≤ past ha μ j t := moment_nn _
lemma scheduled (ht : 0 < t) : past ha μ j t < t ∧ t-past ha μ j t < rate j ∧
    Cut.allowance (rate j / 8) (Cut.spread a μ t (t-past ha μ j t)) ≤ rate j :=
  (Nat.find_spec (possible ha μ j t)).resolve_left ht.not_ge

lemma past_time (ht : 0 < t) :
    Tendsto (fun j => past ha μ j t) atTop (𝓝 t) := by
  have h := rate_zero.const_sub t
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun j => by linarith [(scheduled ha μ j ht).2.1]) (fun j => (scheduled ha μ j ht).1.le)

end Clock
end StableHeat.Joint
