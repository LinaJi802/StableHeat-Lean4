import checks.SimpleIsometry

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

omit [IsProbabilityMeasure P] in
lemma norm_square (hx : MemLp X 2 P) :
    ‖hx.toLp X‖^2 = ∫ w, X w ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (hx.coeFn_toLp.mono fun w hw => by
    simp only [hw,Real.inner_apply,pow_two])

omit [IsProbabilityMeasure P] in
lemma distance_square (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    dist (hx.toLp X) (hy.toLp Y) ^ 2 = ∫ w, (X w-Y w)^2 ∂P := by
  rw [dist_eq_norm,← MemLp.toLp_sub,norm_square]
  rfl

lemma plan_memLp (h : Plan a ℱ t s F) (P : Measure Ω) [IsProbabilityMeasure P] :
    MemLp (uncurry F) 2 (P.prod (StableHeat.intensity a)) :=
  (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).mpr (plan_square h P)

lemma elementary_norm (h : Poisson.Elementary N b t s F X V) :
    ‖(elementary_memLp h).toLp X‖ = ‖(plan_memLp h.plan P).toLp (uncurry F)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_square,norm_square]
  exact elementary_isometry h

lemma elementary_distance (h : Poisson.Elementary N False t s F X V)
    (g : Poisson.Elementary N False t s G Y W) :
    dist ((elementary_memLp h).toLp X) ((elementary_memLp g).toLp Y) =
    dist ((plan_memLp h.plan P).toLp (uncurry F)) ((plan_memLp g.plan P).toLp (uncurry G)) := by
  obtain ⟨U,Z,hu,he⟩ := h.add g.neg
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [distance_square,distance_square]
  refine (integral_congr_ae ?_).trans (elementary_isometry hu)
  filter_upwards [he] with w hw
  rw [hw,sub_eq_add_neg]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.norm_square
#print axioms Manuscript.Mesh.distance_square
#print axioms Manuscript.Mesh.plan_memLp
#print axioms Manuscript.Mesh.elementary_norm
#print axioms Manuscript.Mesh.elementary_distance

