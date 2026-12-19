import checks.RemoveJumpStops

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


lemma mass_set_by_tail (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
    {i j : ℝ≥0} (hij : i ≤ j) (hA : MeasurableSet[HalfLine.shorten (flow a) i] A) :
    (∫ w in A, mass (state a d μ i w) ∂base a) =
    ∫ w in A, mass (state a d μ j w) ∂base a :=
  tendsto_nhds_unique ((remove_jump_stops ha hd μ i.coe_nonneg A).congr'
    (Eventually.of_forall fun n => (held_by_compensation ha hd μ
      (liveStop_stopping a d μ n) (liveStop_nn a d μ n)).setIntegral_eq hij hA))
    (remove_jump_stops ha hd μ j.coe_nonneg A)

/-- Proposition 3.1, Step 2. Remove the jump times using the integrable weak-Lᵅ maximum. -/
theorem true_mass_by_tail (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State) :
    Martingale (fun t : ℝ≥0 => fun w => mass (state a d μ t w))
      (HalfLine.shorten (flow a)) (base a) := by
  have hm (i : ℝ≥0) := (Cut.mass_meas.comp (Cut.adapted a d μ i)).stronglyMeasurable
  constructor
  · exact hm
  intro i j hij
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((HalfLine.shorten (flow a)).le i)
    (mass_by_fatou ha hd μ j.coe_nonneg).int
    (fun _ _ _ => (mass_by_fatou ha hd μ i.coe_nonneg).int.integrableOn)
    (fun _ hA _ => mass_set_by_tail ha hd μ hij hA)
    (hm i).aestronglyMeasurable).symm

end Details

end Manuscript

#print axioms Manuscript.Details.mass_set_by_tail
#print axioms Manuscript.Details.true_mass_by_tail

