import checks.FieldTruncation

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

def previous (l : ℕ) : ℝ × ℝ := (step l,0)

lemma previous_norm (l) : ‖previous l‖ = step l := by
  rw [previous,Prod.norm_def,norm_zero,Real.norm_of_nonneg (step_pos l).le,
    max_eq_left (step_pos l).le]

def delayed (l : ℕ) (X : Lone T) := truncate l (operator T l (previous l) X)

theorem delayed_contract (l) (X Y : Lone T) :
    dist (delayed l X) (delayed l Y) ≤ dist X Y :=
  (truncate_contract _ _ _).trans (operator_contraction _ _ _ _)

lemma delayed_cont (l) : Continuous (delayed (T := T) l) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun X Y => by
    simpa using delayed_contract l X Y)).continuous

lemma delayed_zero (T l) : delayed l (0 : Lone T) = 0 := by
  rw [delayed,map_zero,truncate_zero]

lemma delayed_bound (l) (X : Lone T) :
    dist (delayed l X) X ≤ 2*‖X‖ := by
  have hh := delayed_contract l X 0
  rw [delayed_zero,dist_zero_right,dist_zero_right] at hh
  refine (dist_triangle (delayed l X) 0 X).trans ?_
  rw [dist_zero_right,dist_zero_left,two_mul]
  exact add_le_add hh le_rfl

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.previous_norm
#print axioms Manuscript.Mesh.delayed_contract
#print axioms Manuscript.Mesh.delayed_cont
#print axioms Manuscript.Mesh.delayed_zero
#print axioms Manuscript.Mesh.delayed_bound

