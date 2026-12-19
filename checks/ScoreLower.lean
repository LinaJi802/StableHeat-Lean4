import checks.StateWipe

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Mix (grid Bounds)
variable {a d c L η : ℝ} {μ : State} {U : Rule}

theorem rating_predictable (U : Rule) (a d : ℝ) (μ : State) :
    Predictable (flow a) (fun t w x => rating U a d μ w t x) := by
  let _ : MeasurableSpace (ℝ × World) := pred (flow a)
  have he (t ω x) : rating U a d μ ω t x =
      grade U a x (Cut.state a d μ t (Cut.history t ω)) (Cut.density a d μ t ω x) := by
    rw [rating,Cut.state_wipe,Cut.density,Cut.density,Cut.limit_wipe a d μ le_rfl,
      Cut.history_limit]
  unfold Predictable
  simp_rw [he]
  exact mgrade U a measurable_snd
    (Cut.mstate _ _ _ ((Cut.pred_time (flow a)).comp measurable_fst)
      ((Cut.history_pred a).comp measurable_fst)) (Cut.predictable a d μ)

theorem score_lower (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ c > 0, ∃ H : Bounds, ∀ j : ℕ,
      ∃ U : Rule, U.H = H ∧ U.L = L ∧ U.η = η ∧ U.j = j ∧ IsCompact U.K ∧
        ∀ᶠ d in 𝓝[>] (0:ℝ),
          Predictable (flow a) (fun t w x => rating U a d μ w t x) ∧
          Integrable (scoreFn U a d μ) ((base a).prod (spacetime.restrict box)) ∧
          c*(grid j)^ρ a (Lambda a) ≤
            ∫ w, (∫ z in box, rating U a d μ w z.1 z.2 ∂spacetime) ∂base a := by
  filter_upwards [self_mem_nhdsWithin,Mix.screen ha hμ (Joint.canonicalRun ha μ).solution hη]
    with L hL hs
  obtain ⟨c,hc,H,hs⟩ := hs
  have hp : 0 < c/32 := by positivity
  refine ⟨c/32,hp,relax H,fun j => ?_⟩
  obtain ⟨U,hU,h₁,h₂,h₃,h⟩ := score_mean ha (show 0 < L from hL).le hc hs j
  refine ⟨U,hU,h₁,h₂,h₃,U.compact,?_⟩
  filter_upwards [h] with d hd
  obtain ⟨hi,he⟩ := score_fubini U a d μ
  refine ⟨rating_predictable U a d μ,hi,?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ =>
    integral_nonneg fun _ => (rating_range ..).1)).mp
    (hd.trans ((score_bound U a d μ).trans_eq he.symm))

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.rating_predictable
#print axioms StableHeat.Selection.Randomized.score_lower

