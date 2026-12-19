import checks.StepIsometry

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

lemma conditional_zero (h : Poisson.Elementary N b t s F X V) :
    P[X | ℱ s] =ᵐ[P] fun _ => (0:ℝ) := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) h.centered.1
    (fun _ _ _ => (integrable_const _).integrableOn) _ aestronglyMeasurable_const
  intro D hD _
  rw [integral_zero,h.centered.2 D hD]

lemma step_cross (hs : 0 ≤ s) (hr : s ≤ r) (hf : Slab a s r f)
    (h : Poisson.Elementary N b t r F X V) (hx : MemLp X 2 P)
    (hA : MeasurableSet[ℱ s] A) : (∫ w in A, N.step f w * X w ∂P) = 0 := by
  have hi := (step_memLp N hs hr hf).integrable_mul hx
  have hm := (N.step_meas hs hr hf).stronglyMeasurable
  change (∫ w in A, (N.step f * X) w ∂P) = 0
  rw [← setIntegral_condExp (ℱ.le r) hi (ℱ.mono hr _ hA),
    ← integral_zero Ω ℝ (μ := P.restrict A)]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hm hi h.centered.1,
    conditional_zero h] with w h₁ h₂
  rw [h₁,Pi.mul_apply,h₂,mul_zero]

lemma step_sum (hs : 0 ≤ s) (hr : s ≤ r) (hf : Slab a s r f)
    (h : Poisson.Elementary N b t r F X V) (hx : MemLp X 2 P)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, (N.step f w + X w)^2 ∂P) =
    P.real A * (∫ p, f p ^ 2 ∂StableHeat.intensity a) + ∫ w in A, X w ^ 2 ∂P := by
  have hi : Integrable (fun w => N.step f w * X w) P :=
    (step_memLp N hs hr hf).integrable_mul hx
  have hh := step_integrable_square N hs hr hf
  have he (w) : (N.step f w + X w)^2 =
      (N.step f w ^ 2 + 2*(N.step f w * X w)) + X w ^ 2 := by ring
  have hu : Integrable (fun w => N.step f w ^ 2 + 2*(N.step f w * X w)) P :=
    hh.add (hi.const_mul _)
  simp_rw [he]
  rw [integral_add hu.integrableOn (hx.integrable_sq).integrableOn,
    integral_add hh.integrableOn (hi.const_mul _).integrableOn,integral_const_mul,
    step_cross hs hr hf h hx hA,mul_zero,add_zero,step_isometry N hs hr hf hA]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.conditional_zero
#print axioms Manuscript.Mesh.step_cross
#print axioms Manuscript.Mesh.step_sum

