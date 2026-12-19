import checks.MassHeldMean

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


lemma held_set (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w)
    (hs : 0 ≤ s) (hst : s ≤ t) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, held a d μ τ s w ∂base a) = ∫ w in A, held a d μ τ t w ∂base a := by
  let B := {w | ↑s < τ w}
  have hb : MeasurableSet B := (flow a).le _ _ (hτ.measurableSet_gt s)
  have hm := ((flow a).le _ _ hA).diff hb
  have hi := (held_expectation ha hd μ hτ h₀ hs).1
  have hj := (held_expectation ha hd μ hτ h₀ (hs.trans hst)).1
  have hl : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun _ h k => k.2 h.2
  rw [← Set.inter_union_sdiff A B,setIntegral_union hl hm hi.integrableOn hi.integrableOn,
    setIntegral_union hl hm hj.integrableOn hj.integrableOn]
  refine congrArg₂ (·+·) (held_waiting ha hd μ hτ h₀ hs hst hA) (setIntegral_congr_fun hm ?_)
  exact fun _ h => held_after (le_of_not_gt h.2) hst _ _ _

theorem held_martingale (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w) :
    Martingale (fun t : ℝ≥0 => held a d μ τ t) (HalfLine.shorten (flow a)) (base a) := by
  constructor
  · exact fun i => (held_adapted hτ d μ i).stronglyMeasurable
  intro i j hij
  change (base a)[held a d μ τ j | flow a (i:ℝ)] =ᵐ[base a] held a d μ τ i
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((flow a).le (i:ℝ))
    (held_expectation ha hd μ hτ h₀ j.coe_nonneg).1
    (fun _ _ _ => (held_expectation ha hd μ hτ h₀ i.coe_nonneg).1.integrableOn)
    (fun _ hA _ => held_set ha hd μ hτ h₀ i.coe_nonneg hij hA)
    (held_adapted hτ d μ i).aestronglyMeasurable).symm

lemma liveStop_nn (a d μ n w) : ↑(0:ℝ) ≤ liveStop a d μ n w :=
  Function.le_hittingAfter fun _ h _ => WithTop.coe_le_coe.mpr h

theorem nth_martingale (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n) :
    Martingale (fun t : ℝ≥0 => held a d μ (liveStop a d μ n) t)
      (HalfLine.shorten (flow a)) (base a) ∧
    ∀ t : ℝ, 0 ≤ t → (∫ w, mass (state a d μ ((min (liveStop a d μ n w) (↑t : WithTop ℝ)).untopD 0) w)
      ∂base a) = mass μ :=
  ⟨held_martingale ha hd μ (liveStop_stopping a d μ n) (liveStop_nn a d μ n),
    fun t ht => by
      have hi := (held_expectation ha hd μ (liveStop_stopping a d μ n)
        (liveStop_nn a d μ n) ht).2
      unfold held resumeState capAt at hi
      exact hi⟩

end Details

end Manuscript

#print axioms Manuscript.Details.held_set
#print axioms Manuscript.Details.held_martingale
#print axioms Manuscript.Details.liveStop_nn
#print axioms Manuscript.Details.nth_martingale

