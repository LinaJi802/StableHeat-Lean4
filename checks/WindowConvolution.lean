import checks.TruncatedHeat

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}
variable {x y h c C : ℝ} {B D : ℝ → ℝ → ℝ} {W U : ℝ × ℝ → ℝ}
  {e z q : ℝ × ℝ} {L : Set (ℝ × ℝ)}

def noisyPart (μ : SPDE.State) (u : SPDE.Density Ω) (w : Ω) (z : ℝ × ℝ) :=
  if 0 < z.1 then u z.1 w z.2 - M z.1 z.2 μ else 0

omit m in
lemma window_segment (a d) (u : SPDE.Density Ω) (hz : z.1 ≤ T) :
    segmentField (weightedJump a d u (fromKernel (windowK T) z)) 0 T =
      segmentField (weightedJump a d u (interiorK z.1 z.2)) 0 T := by
  ext w p
  by_cases hs : p.1 ∈ Ioc 0 T
  · simp only [segmentField,ite_eq_left hs,weightedJump,fromWindow hz hs.1]
  simp only [segmentField,ite_eq_right hs]

variable [IsProbabilityMeasure P]

lemma window_convolution (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hz : z.1 ≤ T) :
    LocalIntegral R.toNoise 0 T
      (segmentField (weightedJump a d (R.field d μ) (fromKernel (windowK T) z)) 0 T)
      (fun w => noisyPart μ (R.field d μ) w z) := by
  rw [window_segment a d _ hz]
  by_cases ht : 0 < z.1
  · simp only [noisyPart,ite_eq_left ht]
    exact regular_convolution R ha hd μ ht hz z.2
  have he : segmentField (weightedJump a d (R.field d μ) (interiorK z.1 z.2)) 0 T =
      fun _ _ => 0 := by
    ext w p
    by_cases h : p.1 ∈ Ioc 0 T
    · simp [segmentField,weightedJump,interiorK,not_lt.mpr ((not_lt.mp ht).trans h.1.le)]
    exact ite_eq_right h
  rw [he]
  simp only [noisyPart,ite_eq_right ht]
  exact LocalIntegral.zero _ _ _

end Details

end Manuscript

#print axioms Manuscript.Details.window_segment
#print axioms Manuscript.Details.window_convolution

