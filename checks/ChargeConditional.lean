import checks.ChargeStopped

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


lemma held_set_direct (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w)
    (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, held a d μ τ s w ∂base a) = ∫ w in A, held a d μ τ t w ∂base a := by
  have hc := through_aware hτ (charge_aware ha hd μ hs hst)
  have hz := hc.conditional (fun w p hp => by simp [through,charge,reward,not_lt.mpr hp]) hA
  rw [← integral_congr_ae (ae_restrict_of_ae (held_increment ha hd μ τ hs hst)),
      integral_sub (held_integrable_direct ha hd μ hτ h₀ (hs.trans hst)).integrableOn
        (held_integrable_direct ha hd μ hτ h₀ hs).integrableOn] at hz
  exact (sub_eq_zero.mp hz).symm

theorem held_by_compensation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w) :
    Martingale (fun t : ℝ≥0 => held a d μ τ t) (HalfLine.shorten (flow a)) (base a) := by
  constructor
  · exact fun i => (held_adapted hτ d μ i).stronglyMeasurable
  intro i j hij
  change (base a)[held a d μ τ j | flow a (i:ℝ)] =ᵐ[base a] held a d μ τ i
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le (i:ℝ))
    (held_integrable_direct ha hd μ hτ h₀ j.coe_nonneg)
    (fun _ _ _ => (held_integrable_direct ha hd μ hτ h₀ i.coe_nonneg).integrableOn)
    (fun _ hA _ => held_set_direct ha hd μ hτ h₀ i.coe_nonneg hij hA)
    (held_adapted hτ d μ i).aestronglyMeasurable).symm

theorem level_by_compensation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ k)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w) :
    Martingale (stoppedProcess (fun t : ℝ≥0 => held a d μ τ t) (nnStop (massLevel a d μ k)))
      (HalfLine.shorten (flow a)) (base a) := by
  rw [levels_exact]
  exact held_by_compensation ha hd μ (hτ.min (massLevel_stopping _ _ _ _))
    (fun w => le_min (h₀ w) (massLevel_nn _ _ _ _ w))

/-- The localization in Step 1 of Proposition 3.1, including the n-th jump. -/
theorem local_by_compensation (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n) :
    Locally (fun X => Martingale X (HalfLine.shorten (flow a)) (base a))
      (HalfLine.shorten (flow a))
      (fun t : ℝ≥0 => held a d μ (liveStop a d μ n) t) (base a) := by
  refine ⟨_,levels_localize ha hd μ,fun k => ?_⟩
  rw [stoppedProcess_indicator_comm']
  apply initial_event_martingale (level_by_compensation ha hd μ k
    (liveStop_stopping a d μ n) (liveStop_nn a d μ n))
  have hi := (nnStop_stopping (massLevel_stopping a d μ k)).measurableSet_gt ⊥
  rw [WithTop.coe_bot] at hi
  exact hi

end Details

end Manuscript

#print axioms Manuscript.Details.held_set_direct
#print axioms Manuscript.Details.held_by_compensation
#print axioms Manuscript.Details.level_by_compensation
#print axioms Manuscript.Details.local_by_compensation

