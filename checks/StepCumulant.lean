import checks.UniformHistoryError
import Mathlib.Probability.Moments.MGFAnalytic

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

def active (a : ℝ) (f : StableHeat.Mark → ℝ) := (StableHeat.intensity a).restrict (Function.support f)

lemma active_finite (h : Slab a s t f) : IsFiniteMeasure (active a f) := by
  constructor
  rw [active,Measure.restrict_apply_univ]
  exact h.finite

lemma active_exp (h : Slab a s t f) (x : ℝ) :
    Integrable (fun p => exp (x * f p)) (active a f) := by
  let _ := active_finite h
  have hh := ((h.comp (g := fun y => exp (x*y)-1) (by fun_prop) (by simp)).integrable)
  have hi : Integrable (fun p => exp (x * f p)-1) (active a f) := hh.restrict
  simpa only [Pi.add_def,sub_add_cancel] using hi.add (integrable_const (1:ℝ))

lemma active_interior (h : Slab a s t f) :
    (0:ℝ) ∈ interior (integrableExpSet f (active a f)) := by
  rw [eq_univ_of_forall (fun x => show x ∈ integrableExpSet f (active a f) from active_exp h x),
    interior_univ]
  trivial

lemma step_exponent (h : Slab a s t f) (x : ℝ) :
    (∫ p, Poisson.κ (-x*f p) ∂StableHeat.intensity a) =
    -(active a f).real univ +
      (mgf f (active a f) x - x * ∫ p, f p ∂active a f) := by
  let _ := active_finite h
  have he : (∫ p, Poisson.κ (-x*f p) ∂active a f) =
      (∫ p, Poisson.κ (-x*f p) ∂StableHeat.intensity a) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      rw [notMem_support.mp hp,mul_zero]; simp)
  have hi : Integrable f (active a f) := h.integrable.restrict
  rw [← he]
  simp only [Poisson.κ,neg_mul,neg_neg]
  have ha : Integrable (fun p => exp (x * f p) - 1) (active a f) :=
    (active_exp h x).sub (integrable_const _)
  have hb : Integrable (fun p => -(x * f p)) (active a f) := (hi.const_mul x).neg
  rw [integral_add ha hb,
    integral_sub (active_exp h x) (integrable_const _),integral_const,smul_eq_mul,
    integral_neg,integral_const_mul,mgf]
  ring

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.active_finite
#print axioms Manuscript.Mesh.active_exp
#print axioms Manuscript.Mesh.active_interior
#print axioms Manuscript.Mesh.step_exponent

