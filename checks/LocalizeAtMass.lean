import checks.LevelSequence

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}


lemma initial_event_martingale {f : ℝ≥0 → World → ℝ}
    (h : Martingale f (HalfLine.shorten (flow a)) (base a))
    (hA : MeasurableSet[(HalfLine.shorten (flow a)) ⊥] A) :
    Martingale (fun t => A.indicator (f t)) (HalfLine.shorten (flow a)) (base a) := by
  let 𝓖 := HalfLine.shorten (flow a)
  have hm (t) : MeasurableSet[𝓖 t] A := 𝓖.mono bot_le _ hA
  constructor
  · intro t
    exact ((h.stronglyAdapted t).measurable.indicator (hm t)).stronglyMeasurable
  intro i j hij
  refine (condExp_indicator (h.integrable j) (hm i)).trans ?_
  filter_upwards [h.condExp_ae_eq hij] with w hw
  by_cases he : w ∈ A
  · rw [indicator_of_mem he,indicator_of_mem he,hw]
  · rw [indicator_of_notMem he,indicator_of_notMem he]

theorem level_martingale (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ k)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w) :
    Martingale (stoppedProcess (fun t : ℝ≥0 => held a d μ τ t) (nnStop (massLevel a d μ k)))
      (HalfLine.shorten (flow a)) (base a) := by
  rw [levels_exact]
  exact held_martingale ha hd μ (hτ.min (massLevel_stopping _ _ _ _))
    (fun w => le_min (h₀ w) (massLevel_nn _ _ _ _ w))

/-- The localization in Step 1 of Proposition 3.1, including the n-th jump. -/
theorem nth_local (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n) :
    Locally (fun X => Martingale X (HalfLine.shorten (flow a)) (base a))
      (HalfLine.shorten (flow a))
      (fun t : ℝ≥0 => held a d μ (liveStop a d μ n) t) (base a) := by
  refine ⟨_,levels_localize ha hd μ,fun k => ?_⟩
  rw [stoppedProcess_indicator_comm']
  apply initial_event_martingale (level_martingale ha hd μ k
    (liveStop_stopping a d μ n) (liveStop_nn a d μ n))
  have hi := (nnStop_stopping (massLevel_stopping a d μ k)).measurableSet_gt ⊥
  rw [WithTop.coe_bot] at hi
  exact hi

theorem levels_disappear (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ τ) :
    ∀ᵐ w ∂base a, ∀ T : ℝ≥0, ∀ᶠ k : ℕ in atTop, ∀ t ≤ T,
      stoppedProcess (fun s : ℝ≥0 => held a d μ τ s) (nnStop (massLevel a d μ k)) t w =
      held a d μ τ t w := by
  filter_upwards [(levels_localize ha hd μ).tendsto_top] with w hw T
  filter_upwards [(tendsto_order.mp hw).1 _ (WithTop.coe_lt_top T)] with k hk t ht
  exact stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht).trans hk.le)

end Details

end Manuscript

#print axioms Manuscript.Details.initial_event_martingale
#print axioms Manuscript.Details.level_martingale
#print axioms Manuscript.Details.nth_local
#print axioms Manuscript.Details.levels_disappear

