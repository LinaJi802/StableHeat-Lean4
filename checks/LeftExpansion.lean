import checks.StateWipe

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Cloud
variable {a d s t : ℝ} {μ : State} {ω : World} {p : Mark}

/-- The sum over the strictly earlier jumps. No generic-position
condition is imposed on t. -/
def leftSource (a d : ℝ) (μ : State) (ω : World) (p : Mark) (t : ℝ) :=
  if p.1 < t then source a d μ ω p t else 0

lemma Good.left_expansion (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (t : ℝ) :
    state a d μ t (wipe t ω) = beam a d μ 1 t +
      ∑ p ∈ h.points t, leftSource a d μ ω p t := by
  rw [state_wipe]
  suffices he : rawState a d μ t (history t ω) = ((beam a d μ 1 t +
      ∑ p ∈ h.points t, leftSource a d μ ω p t : State) : Measure ℝ) by
    apply FiniteMeasure.toMeasure_injective
    rw [state,trimState_eq,he]
    rw [he]
    exact measure_lt_top _ _
  ext A hA
  rw [rawState_apply _ _ _ _ _ hA,FiniteMeasure.toMeasure_add,coe_sum,add_apply,
    _root_.sum_apply,history_N,← lintegral_indicator (pastSet_meas _)]
  congr 1
  · simp [beam,first]
  have hg (p : Mark) (hp : p ∈ pastSet t) :
      limit a d μ (history t ω) p.1 p.2.1 = limit a d μ ω p.1 p.2.1 := by
    rw [← history_limit a d μ p.1 (history t ω),← history_wipe (show p.1 < t from hp).le]
    have hs : history p.1 (wipe t ω) = history p.1 ω := by
      funext i
      apply FiniteMeasure.toMeasure_injective
      change ((ω i : Measure Mark).restrict (level t)ᶜ).restrict (pastSet p.1) = _
      rw [Measure.restrict_restrict (pastSet_meas _),inter_eq_left.mpr
        (show pastSet p.1 ⊆ (level t)ᶜ from fun _ hq => (lt_trans hq hp).ne)]
      rfl
    rw [hs,history_limit]
  have hm (p : Mark) :
      (pastSet t).indicator (fun v => response a d μ t (history t ω) v A) p =
        (if p.1 < t then response a d μ t ω p A else 0) := by
    by_cases hp : p.1 < t
    · rw [indicator_of_mem (show p ∈ pastSet t from hp),ite_eq_left hp]
      simp only [response,bill,pay,hg p hp]
    rw [indicator_of_notMem (show p ∉ pastSet t from hp),ite_eq_right hp]
  simp_rw [hm]
  refine (h.lsum (fun p hp => ?_)).trans (Finset.sum_congr rfl fun p hp => ?_)
  · split at hp
    · simp only [response] at hp
      split at hp
      · rename_i hs
        refine ⟨hs,pos_iff_ne_zero.mpr fun hb => ?_⟩
        simp [hb] at hp
      · simp at hp
    · contradiction
  · unfold leftSource
    split
    · rw [h.source_response ha hd hp]
    rfl

end StableHeat.Cut

#print axioms StableHeat.Cut.Good.left_expansion

