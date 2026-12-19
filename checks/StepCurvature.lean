import checks.StepTransform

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

lemma affine_curvature (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => y*x) 0 = 0 := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,deriv_mul_const_field',deriv_id'']
  exact deriv_const _ _

lemma step_curvature (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (hf : Slab a s t f)
    (hA : MeasurableSet[ℱ s] A) (h : P.real A ≠ 0) :
    iteratedDeriv 2 (cgf (N.step f) (P.restrict A)) 0 =
      ∫ p, f p ^ 2 ∂StableHeat.intensity a := by
  rw [step_cgf N hs ht hf hA h,iteratedDeriv_const_add (by decide : 0 < 2),
    iteratedDeriv_sub (analyticAt_mgf (active_interior hf)).contDiffAt (by fun_prop),
    affine_curvature,sub_zero,iteratedDeriv_mgf_zero (active_interior hf)]
  change (∫ p in Function.support f, f p ^ 2 ∂StableHeat.intensity a) = _
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
    rw [notMem_support.mp hp]; norm_num

lemma centered_curvature {Q : Measure Ω} (h : 0 ∈ interior (integrableExpSet X Q))
    (hx : (∫ w, X w ∂Q) = 0) :
    iteratedDeriv 2 (cgf X Q) 0 = (∫ w, X w ^ 2 ∂Q) / Q.real univ := by
  rw [iteratedDeriv_two_cgf h,deriv_cgf_zero h,hx,mgf_zero']
  simp

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.affine_curvature
#print axioms Manuscript.Mesh.step_curvature
#print axioms Manuscript.Mesh.centered_curvature

