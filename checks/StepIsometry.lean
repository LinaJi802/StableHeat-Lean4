import checks.StepCurvature

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]

theorem step_isometry (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : Slab a s t f) (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, N.step f w ^ 2 ∂P) = P.real A * (∫ p, f p ^ 2 ∂StableHeat.intensity a) := by
  by_cases h : P.real A = 0
  · have he := (measureReal_eq_zero_iff (measure_ne_top P _)).mp h
    rw [Measure.restrict_eq_zero.mpr he,h,zero_mul,integral_zero_measure]
  have he := centered_curvature (step_interior N hs ht hf A) (N.step_centered hs ht hf hA)
  rw [step_curvature N hs ht hf hA h,measureReal_restrict_apply_univ] at he
  rw [mul_comm]
  exact (div_eq_iff h).mp he.symm

lemma step_memLp (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : Slab a s t f) : MemLp (N.step f) 2 P := by
  have hm : AEStronglyMeasurable (N.step f) P := ((N.step_meas hs ht hf).mono (ℱ.le _) le_rfl).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hm).mpr (step_integrable_square N hs ht hf)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.step_isometry
#print axioms Manuscript.Mesh.step_memLp

