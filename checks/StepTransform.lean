import checks.StepCumulant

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

lemma step_exponential (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : Slab a s t f) (x : ℝ) :
    Integrable (fun w => exp (x * N.step f w)) P := by
  simpa only [Noise.step_scale,show ∀ y : ℝ, -(-x*y) = x*y by intro y; ring] using N.step_exp hs ht (hf.mul (-x))

lemma step_interior (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : Slab a s t f) (A : Set Ω) :
    (0:ℝ) ∈ interior (integrableExpSet (N.step f) (P.restrict A)) := by
  rw [eq_univ_of_forall (fun x => show x ∈ integrableExpSet (N.step f) (P.restrict A)
    from (step_exponential N hs ht hf x).restrict),interior_univ]
  trivial

lemma step_integrable_square (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : Slab a s t f) : Integrable (fun w => N.step f w ^ 2) P := by
  simpa only [Measure.restrict_univ] using integrable_pow_of_mem_interior_integrableExpSet (step_interior N hs ht hf univ) 2

omit [IsProbabilityMeasure P] in
lemma step_cgf (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (hf : Slab a s t f)
    (hA : MeasurableSet[ℱ s] A) (h : P.real A ≠ 0) :
    cgf (N.step f) (P.restrict A) =
    fun x => (log (P.real A) - (active a f).real univ) +
      (mgf f (active a f) - (fun y => y * ∫ p, f p ∂active a f)) x := by
  ext x
  have he : mgf (N.step f) (P.restrict A) x =
      P.real A * exp (∫ p, Poisson.κ (-x * f p) ∂StableHeat.intensity a) := by
    simpa only [mgf,Noise.step_scale,show ∀ y : ℝ, -(-x*y) = x*y by intro y; ring] using
      N.step_laplace hs ht (hf.mul (-x)) hA
  rw [cgf,he,Real.log_mul h (exp_pos _).ne',Real.log_exp,step_exponent hf,Pi.sub_apply]
  ring

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.step_exponential
#print axioms Manuscript.Mesh.step_interior
#print axioms Manuscript.Mesh.step_integrable_square
#print axioms Manuscript.Mesh.step_cgf

