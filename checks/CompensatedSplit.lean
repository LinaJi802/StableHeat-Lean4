import checks.SplitJumpCost

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}
open SPDE.Dynkin Jump
variable {Y : SPDE.Path Ω} {v : SPDE.Density Ω} {T ε : ℝ}
variable {F : Poisson.Field Ω} {H : SPDE.Density Ω} {I : ℝ → Ω → ℝ}

def SplitCost (P : Measure Ω) (a T : ℝ) (F : Poisson.Field Ω) (H : SPDE.Density Ω) :=
  let J := uncurry (segmentField F 0 T)
  let L := uncurry (segmentField (linearField H) 0 T)
  IntegrableOn (fun p => |J p|) {p | 1 < |L p|} (P.prod (intensity a)) ∧
  IntegrableOn (fun p => (J p)^2) {p | |L p| ≤ 1} (P.prod (intensity a))

omit [IsProbabilityMeasure P] in
lemma controlled_split (ha : a ∈ Ioo (1:ℝ) 2) (hp : SPDE.Predictable ℱ H)
    (hi : inputPower P a T H < ∞) (hf : Known ℱ F) (hb : Poisson.Controlled P a T F H) :
    SplitCost P a T F H := by
  have hL := linearField_known hp
  have hc := finite_cost ha hp hi hL (ae_of_all _ fun _ _ => le_rfl)
  apply cost_split (hf.segment 0 T).meas (hL.segment 0 T).meas hc.finite
  filter_upwards [hb] with p hh
  simp only [uncurry,segmentField]
  split
  · exact hh (by assumption)
  · exact le_rfl

end Details

end Manuscript

#print axioms Manuscript.Details.controlled_split

