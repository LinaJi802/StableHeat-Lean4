import checks.VerticalIncrement
import StableHeat.Jump.Power
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

def chord (r t : ℝ) := ((1+t)/2)^r - ((1-t)/2)^r
def chordSlope (r t : ℝ) := r/2 * (((1+t)/2)^(r-1)+((1-t)/2)^(r-1))

lemma chord_deriv (r : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (chord r) (chordSlope r t) t := by
  have h₁ : 0 < (1+t)/2 := by linarith [ht.1]
  have h₂ : 0 < (1-t)/2 := by linarith [ht.2]
  refine ((((hasDerivAt_id' t).const_add 1).div_const 2 |>.rpow_const
    (p := r) (.inl h₁.ne')).sub ((((hasDerivAt_id' t).const_sub 1).div_const 2).rpow_const
    (p := r) (.inl h₂.ne'))).congr_deriv ?_
  rw [chordSlope]
  ring

lemma chord_second (r : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (chord r)) (r*(r-1)/4 * chord (r-2) t) t := by
  have he : chordSlope r =ᶠ[𝓝 t] deriv (chord r) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (chord_deriv r hu).deriv.symm
  have h₁ : 0 < (1+t)/2 := by linarith [ht.1]
  have h₂ : 0 < (1-t)/2 := by linarith [ht.2]
  refine HasDerivAt.congr_of_eventuallyEq ?_ he.symm
  refine (((((hasDerivAt_id' t).const_add 1).div_const 2 |>.rpow_const
    (p := r-1) (.inl h₁.ne')).add ((((hasDerivAt_id' t).const_sub 1).div_const 2).rpow_const
    (p := r-1) (.inl h₂.ne'))).const_mul (r/2)).congr_deriv ?_
  rw [chord,show r-1-1 = r-2 by ring]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.chord_deriv
#print axioms Manuscript.Details.chord_second

