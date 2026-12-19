import checks.ElementarySquare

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

theorem elementary_conditional (h : Poisson.Elementary N b t s F X V)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, X w ^ 2 ∂P) = ∫ w in A, energy a F w ∂P := by
  induction h generalizing A with
  | zero => simp [energy]
  | @branch s F G X Y V W D dec hd hf hg ih ig =>
    have hb := ℱ.le s _ hd
    have hx : (fun w => D.piecewise X Y w ^ 2) =
        D.piecewise (fun w => X w ^ 2) (fun w => Y w ^ 2) := by
      ext w
      by_cases hh : w ∈ D <;> simp [hh]
    have he : energy a (D.piecewise F G) = D.piecewise (energy a F) (energy a G) := by
      ext w
      by_cases hh : w ∈ D <;> simp [energy,hh]
    rw [hx,he,split_event hb (elementary_memLp hf).integrable_sq
      (elementary_memLp hg).integrable_sq,split_event hb (energy_int hf) (energy_int hg),
      ih (hA.inter hd),ig (hA.diff hd)]
  | @cons s r F X V hs hr _ f hf _ h ih =>
    rw [step_sum hs hr hf h (elementary_memLp h) hA,ih (ℱ.mono hr _ hA),
      integral_congr_ae (ae_restrict_of_ae (step_energy hf h)),
      integral_add (integrable_const _) (energy_int h).integrableOn,setIntegral_const,smul_eq_mul]

theorem elementary_isometry (h : Poisson.Elementary N b t s F X V) :
    (∫ w, X w ^ 2 ∂P) = ∫ q, squareField F q ∂P.prod (StableHeat.intensity a) := by
  have he := elementary_conditional h (A := univ) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at he
  rw [integral_prod _ (plan_square h.plan P)]
  exact he

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.elementary_conditional
#print axioms Manuscript.Mesh.elementary_isometry

