import checks.UniformWindowError
import checks.GaussianFourth

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

def pointInitial : SPDE.State := ⟨Measure.dirac (0:ℝ),inferInstance⟩

lemma mass_point_initial : mass pointInitial = 1 := by
  simp [mass,pointInitial,MeasureTheory.FiniteMeasure.mass]

lemma point_initial_ne : pointInitial ≠ 0 := by
  intro h
  have hu := mass_point_initial
  rw [h] at hu
  simp [mass] at hu

lemma point_heat (t x) : M t x pointInitial = Heat.K t (x-0) := by
  change (∫ y, Heat.K t (y-x) ∂Measure.dirac (0:ℝ)) = _
  rw [integral_dirac,zero_sub,Heat.K_even,sub_zero]

lemma point_fourth (ht : 0 < t) :
    (∫ x, Heat.K t (x-0) * x^4) = 3*t^2 := by
  rw [← Heat.P_density (f := fun x => x^4) (by fun_prop) ht,Heat.P]
  simp_rw [zero_add,mul_pow]
  rw [integral_const_mul,Growth.gaussian_even.2,
    show √t ^ 4 = t^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt ht.le],mul_comm]

lemma point_fourth_budget (ht : 0 < t) :
    Budget volume (fun x => M t x pointInitial * x^4) (3*t^2) := by
  simp_rw [point_heat]
  refine ⟨ae_of_all _ fun x => mul_nonneg (Heat.K_pos ht _).le (by positivity),?_,
    (point_fourth ht).le⟩
  exact Integrable.of_integral_ne_zero ((point_fourth ht).trans_ne (by positivity))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.mass_point_initial
#print axioms Manuscript.Mesh.point_initial_ne
#print axioms Manuscript.Mesh.point_heat
#print axioms Manuscript.Mesh.point_fourth
#print axioms Manuscript.Mesh.point_fourth_budget

