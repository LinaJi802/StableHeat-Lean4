import checks.HeatInGivenFiltration
import checks.CutByScans

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]

variable {A : Set Ω} {D : Set (Measure StableHeat.Mark)} {Z : World → ℝ}


open Heat FindMark
variable {f : ℝ → ℝ} {F : Set StableHeat.Mark}

theorem heat_by_counts (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hF : MeasurableSet F) (hi : StableHeat.intensity a F < ∞) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) :
    P[(fun w => SPDE.eval (countPath R F μ d t w) f) | ℱ s] =ᵐ[P]
      fun w => SPDE.eval (countPath R F μ d s w) (Heat.P (t-s) f) := by
  have he := count_agreement R ha hd hF hi μ
  refine EventuallyEq.trans (condExp_congr_ae ?_) ((heat_given R ha hd μ hs hst hf).trans ?_)
  · filter_upwards [he] with w hw
    rw [hw.1 t (hs.trans hst)]
  · filter_upwards [he] with w hw
    rw [hw.1 s hs]

theorem martingale_by_counts (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hF : MeasurableSet F) (hi : StableHeat.intensity a F < ∞) (μ) :
    Martingale (fun t : ℝ≥0 => fun w => mass (countPath R F μ d t w))
      (HalfLine.shorten ℱ) P := by
  constructor
  · intro t
    exact (Cut.mass_meas.comp
      ((equation_by_counts R ha hd hF hi μ).adapted t t.coe_nonneg)).stronglyMeasurable
  intro i j hij
  have he := heat_by_counts R ha hd hF hi μ i.coe_nonneg (t := j) hij (BB.const 1)
  rw [show Heat.P ((j:ℝ)-i) (fun _ => 1) = fun _ => 1 from funext (P_const 1 _)] at he
  simp only [eval_one] at he
  exact he

end Details

end Manuscript

#print axioms Manuscript.Details.heat_by_counts
#print axioms Manuscript.Details.martingale_by_counts

