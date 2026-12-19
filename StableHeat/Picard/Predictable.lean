import StableHeat.Picard.History

/-! Dependence only on the strictly earlier configuration, for all times and all samples. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

lemma history_iter (a d μ t ω x n) :
    iterate a d μ n (history t ω) t x = iterate a d μ n ω t x := by
  suffices ∀ r ≤ t, ∀ y, iterate a d μ n (history t ω) r y = iterate a d μ n ω r y from
    this t le_rfl x
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro r hr y
    simp only [iterate,action,history_N]
    congr 1
    have he : Function.support (fun p => carry a d r y p * pay a d (iterate a d μ n)
        (history t ω) p) ⊆ pastSet t := by
      intro p hp
      by_contra hn
      have hu : ¬(0 < p.1 ∧ p.1 < r) := fun h => hn (h.2.trans_le hr)
      exact hp (mul_eq_zero_of_left (show carry a d r y p = 0 from ite_eq_right hu) _)
    rw [setLIntegral_eq_of_support_subset he]
    apply lintegral_congr
    intro p
    by_cases hp : 0 < p.1 ∧ p.1 < r
    · rw [pay,pay,ih _ (hp.2.le.trans hr)]
    · simp [carry,hp]

lemma history_limit (a d μ t ω x) :
    limit a d μ (history t ω) t x = limit a d μ ω t x :=
  iSup_congr fun n => history_iter a d μ t ω x n

theorem predictable (a d μ) : Predictable (flow a) (density a d μ) := by
  let _ : MeasurableSpace (ℝ × World) := pred (flow a)
  have h : Measurable (fun w : (ℝ × World) × ℝ =>
      (limit a d μ (history w.1.1 w.1.2) w.1.1 w.2).toReal) :=
    ((mlimit a d μ).comp ((history_pred a).comp measurable_fst)
      ((pred_time (flow a)).comp measurable_fst) measurable_snd).ennreal_toReal
  simp_rw [history_limit] at h
  exact h

end StableHeat.Cut
