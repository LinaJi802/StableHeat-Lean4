import checks.ScoreLower
import checks.LeftAtEveryTime

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Mix (grid Bounds)
variable {a d c L η : ℝ} {μ : State} {U : Rule}

def leftRating (U : Rule) (a d : ℝ) (μ : State) (w : World) (t x : ℝ) :=
  grade U a x (Function.leftLim (fun r => Cut.state a d μ (max r 0) w) t)
    (Cut.density a d μ t w x)

theorem pre_mark_rating (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State) :
    ∀ᵐ w ∂base a, ∀ U : Rule, ∀ t > 0, ∀ x,
      rating U a d μ w t x = leftRating U a d μ w t x := by
  filter_upwards [Cut.good ha hd μ] with w hw U t ht x
  rw [rating,leftRating,hw.wipe_left (zero_lt_one.trans ha.1) hd.le ht,
    Cut.density,Cut.density,Cut.limit_wipe a d μ le_rfl,Cut.history_limit]

/-- (3.16) directly on the left-limit score. Predictable representatives
agree simultaneously at all positive times, including jump times. -/
theorem pre_mark_lower (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ c > 0, ∃ H : Bounds, ∀ j : ℕ,
      ∃ U : Rule, U.H = H ∧ U.L = L ∧ U.η = η ∧ U.j = j ∧ IsCompact U.K ∧
        ∀ᶠ d in 𝓝[>] (0:ℝ),
          Integrable (fun w => ∫ z in box, leftRating U a d μ w z.1 z.2 ∂spacetime) (base a) ∧
          c*(grid j)^ρ a (Lambda a) ≤
            ∫ w, (∫ z in box, leftRating U a d μ w z.1 z.2 ∂spacetime) ∂base a := by
  filter_upwards [score_lower ha hμ hη] with L hL
  obtain ⟨c,hc,H,hs⟩ := hL
  refine ⟨c,hc,H,fun j => ?_⟩
  obtain ⟨U,he,hu,h₁,h₂,hK,hr⟩ := hs j
  refine ⟨U,he,hu,h₁,h₂,hK,?_⟩
  filter_upwards [self_mem_nhdsWithin,hr] with d hd h
  have hh : (fun w => ∫ z in box, rating U a d μ w z.1 z.2 ∂spacetime) =ᵐ[base a]
      fun w => ∫ z in box, leftRating U a d μ w z.1 z.2 ∂spacetime := by
    filter_upwards [pre_mark_rating ha (show 0 < d from hd) μ] with w hw
    exact setIntegral_congr_fun box_meas (fun z hz =>
      hw U _ (zero_lt_one.trans_le (box_time hz).1) _)
  have hf : IsFiniteMeasure (spacetime.restrict box) :=
    ⟨by rw [Measure.restrict_apply_univ,box_mass]; exact ENNReal.ofReal_lt_top⟩
  exact ⟨h.2.1.integral_prod_left.congr hh,h.2.2.trans_eq (integral_congr_ae hh)⟩

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.pre_mark_rating
#print axioms StableHeat.Selection.Randomized.pre_mark_lower

