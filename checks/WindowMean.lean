import checks.WindowTail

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
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable {Z : SPDE.Path Ω}
variable {κ : ℕ → ℕ} {q : ℚ} {ψ : ℝ → ℝ} {g' : ℝ → ℝ}

variable (H₀ : LimitField N μ T u)
include H₀

lemma LimitField.outer_nn (n w) : 0 ≤ outerMass n T u w :=
  integral_nonneg fun _ => mul_nonneg (H₀.nonneg _ _ _) (tail_bounds _ _).1

lemma LimitField.outer_le (n) :
    outerMass n T u ≤ᵐ[P] fun w => ∫ z, Joint.panel u w z ∂strip T := by
  filter_upwards [H₀.finite] with w hw
  exact integral_mono (tail_int hw) hw fun z =>
    mul_le_of_le_one_right (H₀.nonneg _ _ _) (tail_bounds _ _).2

lemma LimitField.outer_budget (n) :
    Budget P (outerMass n T u) (∫ w, outerMass n T u w ∂P) := by
  have hb := H₀.mass.mono (outerMass_meas H₀.pred n T) (ae_of_all _ (H₀.outer_nn n))
    (H₀.outer_le n)
  exact ⟨hb.nn,hb.int,le_rfl⟩

theorem LimitField.outer_limit :
    Tendsto (fun n => ∫ w, outerMass n T u w ∂P) atTop (𝓝 0) := by
  rw [← integral_zero (μ := P) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (H₀.outer_budget n).int.1)
    H₀.mass.int ?_ (H₀.finite.mono fun _ h => tail_tendsto h)
  intro n
  filter_upwards [H₀.outer_le n] with w hw
  exact (Real.norm_of_nonneg (H₀.outer_nn n w)).trans_le hw

theorem LimitField.reader :
    Reading P ℱ u (fun w => pack T (Joint.panel u w)) := by
  exact ⟨H₀.pred,packed_represents H₀.finite,
    ae_of_all _ fun _ => packed_positive (fun _ => H₀.nonneg _ _ _)⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitField.outer_nn
#print axioms Manuscript.Mesh.LimitField.outer_budget
#print axioms Manuscript.Mesh.LimitField.outer_limit
#print axioms Manuscript.Mesh.LimitField.reader

