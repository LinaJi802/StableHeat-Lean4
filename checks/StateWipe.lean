import checks.ScoreFubini
import StableHeat.Picard.Predictable

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Cloud
variable {s t : ℝ}

lemma history_wipe (h : s ≤ t) (ω : World) :
    history s (wipe t ω) = history s (history t ω) := by
  funext i
  apply FiniteMeasure.toMeasure_injective
  change ((ω i : Measure Mark).restrict (level t)ᶜ).restrict (pastSet s) =
    ((ω i : Measure Mark).restrict (pastSet t)).restrict (pastSet s)
  rw [Measure.restrict_restrict (pastSet_meas _),Measure.restrict_restrict (pastSet_meas _),
    inter_eq_left.mpr (show pastSet s ⊆ (level t)ᶜ from
      fun _ hm => (lt_of_lt_of_le hm h).ne),inter_eq_left.mpr (pastSet_mono h)]

lemma limit_wipe (a d μ) (h : s ≤ t) (ω : World) (x : ℝ) :
    limit a d μ (wipe t ω) s x = limit a d μ (history t ω) s x := by
  rw [← history_limit a d μ s (wipe t ω),history_wipe h,history_limit]

lemma response_wipe (a d μ t ω p) :
    response a d μ t (wipe t ω) p = response a d μ t (history t ω) p := by
  by_cases hp : p.1 ∈ Ioc 0 t
  · simp only [response,ite_eq_left hp,bill,pay,limit_wipe a d μ hp.2]
  · simp only [response,ite_eq_right hp]

theorem state_wipe (a d μ t ω) :
    state a d μ t (wipe t ω) = state a d μ t (history t ω) := by
  have he : N (history t ω) = (N (wipe t ω)).restrict (pastSet t) := by
    have hw : N (wipe t ω) = (N ω).restrict (level t)ᶜ :=
      (Measure.restrict_sum _ (mlevel t).compl).symm
    rw [hw,history_N,Measure.restrict_restrict (pastSet_meas _),
      inter_eq_left.mpr (show pastSet t ⊆ (level t)ᶜ from fun _ h => (show _ < t from h).ne)]
  apply congrArg trimState
  ext A hA
  rw [rawState_apply _ _ _ _ _ hA,rawState_apply _ _ _ _ _ hA,he]
  congr 1
  have hn : ∀ᵐ p ∂N (wipe t ω), p ∉ level t := by
    have hN : N (wipe t ω) = (N ω).restrict (level t)ᶜ :=
      (Measure.restrict_sum _ (mlevel t).compl).symm
    rw [hN]
    exact ae_restrict_mem (mlevel t).compl
  rw [← lintegral_indicator (pastSet_meas _)]
  apply lintegral_congr_ae
  filter_upwards [hn] with p hp
  by_cases h : p ∈ pastSet t
  · rw [indicator_of_mem h,response_wipe]
  rw [indicator_of_notMem h,response,ite_eq_right (show p.1 ∉ Ioc 0 t from
    fun ht => h (lt_of_le_of_ne ht.2 hp)),FunLike.coe_zero,Pi.zero_apply]

end StableHeat.Cut

#print axioms StableHeat.Cut.history_wipe
#print axioms StableHeat.Cut.limit_wipe
#print axioms StableHeat.Cut.response_wipe
#print axioms StableHeat.Cut.state_wipe

