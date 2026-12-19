import checks.StepOrthogonal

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

def energy (a : ℝ) (F : Poisson.Field Ω) (w : Ω) :=
  ∫ p, F w p ^ 2 ∂StableHeat.intensity a

def squareField (F : Poisson.Field Ω) (q : Ω × StableHeat.Mark) := F q.1 q.2 ^ 2

lemma plan_square (h : Plan a ℱ t s F) (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable (squareField F) (P.prod (StableHeat.intensity a)) :=
  (h.comp (g := fun x => x^2) (by fun_prop) (by norm_num)).int P

lemma energy_int (h : Poisson.Elementary N b t s F X V) :
    Integrable (energy a F) P := (plan_square h.plan P).integral_prod_left

lemma elementary_memLp (h : Poisson.Elementary N b t s F X V) : MemLp X 2 P := by
  induction h with
  | zero => exact memLp_const _
  | branch D hd _ _ ih ig =>
    exact MemLp.piecewise (ℱ.le _ _ hd).nullMeasurableSet (ih.restrict _) (ig.restrict _)
  | cons hs hr _ hf _ _ ih => exact (step_memLp N hs hr hf).add ih

lemma step_energy (hf : Slab a s r f) (h : Poisson.Elementary N b t r F X V) :
    energy a (fun w p => f p + F w p) =ᵐ[P]
      fun w => (∫ p, f p ^ 2 ∂StableHeat.intensity a) + energy a F w := by
  have hi := (hf.comp (g := fun x => x^2) (by fun_prop) (by norm_num)).integrable
  filter_upwards [(plan_square h.plan P).prod_right_ae] with w hw
  have he (p) : (f p + F w p)^2 = f p ^ 2 + F w p ^ 2 := by
    by_cases hp : p.1 ≤ r
    · simp [(h.properties w).1 _ hp]
    · simp [hf.time p (fun hh => hp hh.2)]
  have hu : Integrable (fun p => F w p ^ 2) (StableHeat.intensity a) := hw
  simp only [energy,he,integral_add hi hu]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.plan_square
#print axioms Manuscript.Mesh.energy_int
#print axioms Manuscript.Mesh.elementary_memLp
#print axioms Manuscript.Mesh.step_energy

