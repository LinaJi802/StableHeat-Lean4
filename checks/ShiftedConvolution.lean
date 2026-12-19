import checks.WindowConvolution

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

omit m in
lemma shifted_kernel_segment (a d) (u : SPDE.Density Ω) (T : ℝ) (W : ℝ × ℝ → ℝ) (e z : ℝ × ℝ) :
    segmentField (weightedJump a d u (fromKernel (translatedDifference W e) z)) 0 T =
      fun w p => segmentField (weightedJump a d u (fromKernel W (z+e))) 0 T w p +
        -segmentField (weightedJump a d u (fromKernel W z)) 0 T w p := by
  ext w p
  simp only [segmentField,weightedJump,fromKernel,translatedDifference,
    show z - (p.1,p.2.1) + e = z + e - (p.1,p.2.1) by abel]
  split <;> ring

theorem shift_convolution [IsProbabilityMeasure P] (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hz : z.1 ≤ T) (he : (z+e).1 ≤ T) :
    LocalIntegral R.toNoise 0 T
      (segmentField (weightedJump a d (R.field d μ)
        (fromKernel (translatedDifference (windowK T) e) z)) 0 T)
      (fun w => translatedDifference (noisyPart μ (R.field d μ) w) e z) := by
  rw [shifted_kernel_segment]
  exact ((window_convolution R ha hd μ he).add (window_convolution R ha hd μ hz).neg).congr
    (ae_of_all _ fun _ => (sub_eq_add_neg _ _).symm)

end Details

end Manuscript

#print axioms Manuscript.Details.shifted_kernel_segment
#print axioms Manuscript.Details.shift_convolution

