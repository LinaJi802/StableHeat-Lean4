import checks.BlockOperator
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}

def operator (T : ℝ) (l : ℕ) (r : ℝ × ℝ) : Lone T →L[ℝ] Lone T :=
  (blockLinear T l r).mkContinuous 1 fun x => by rw [one_mul]; exact blockLinear_bound x l r

lemma operator_ae (X : Lone T) (l r) :
    ⇑(operator T l r X) =ᵐ[strip T] grid T l r (extend X) := blockLinear_ae X l r

theorem operator_contraction (l r) (X Y : Lone T) :
    dist (operator T l r X) (operator T l r Y) ≤ dist X Y := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact blockLinear_bound _ _ _

lemma operator_range (T l r) :
    LinearMap.range (operator T l r).toLinearMap ≤
      Submodule.span ℝ (unitBlock T (step l) '' (↑(cells T l) : Set (ℤ × ℤ))) := by
  rintro _ ⟨X,rfl⟩
  change (∑ j ∈ cells T l, coefficient T (step l) r j X • unitBlock T (step l) j) ∈ _
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)

theorem operator_finite (T l r) :
    FiniteDimensional ℝ (LinearMap.range (operator T l r).toLinearMap) := by
  have h := Module.Finite.span_of_finite ℝ ((cells T l).finite_toSet.image (unitBlock T (step l)))
  exact Submodule.finiteDimensional_of_le (operator_range T l r)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.operator_ae
#print axioms Manuscript.Mesh.operator_contraction
#print axioms Manuscript.Mesh.operator_range
#print axioms Manuscript.Mesh.operator_finite

