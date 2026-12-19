import checks.ExpectedJumpCosts
import checks.DoobSquare

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T v x y : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {F : Poisson.Field Ω} {H : SPDE.Density Ω}

variable [IsProbabilityMeasure P] {I : ℝ → Ω → ℝ}

theorem low_peak (hI : IntegralOn N₀ (lowMark H F v) T I) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hh : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) (hv : 0 < v) :
    Budget P (fun w => peak I T w ^ 2)
      (16 * v^((2:ℝ)-a) * (inputPower P a T H).toReal) := by
  exact (Mesh.bounded_square_maximal hI hT (split_known hh hf v).1
    (lowMark_budget ha hh hi hf hb hv)).bigger (by ring_nf; exact le_rfl)

theorem split_integrals (N : Poisson.Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hh : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) (v : ℝ) :
    (∃ I, IntegralOn N (lowMark H F v) T I) ∧
      ∃ J, IntegralOn N (highMark H F v) T J :=
  ⟨controlled_process N ha hT hh hi (split_known hh hf v).1 (split_control hb v).1,
   controlled_process N ha hT hh hi (split_known hh hf v).2 (split_control hb v).2⟩

end Details

end Manuscript

#print axioms Manuscript.Details.low_peak
#print axioms Manuscript.Details.split_integrals

