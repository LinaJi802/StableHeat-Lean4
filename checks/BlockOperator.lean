import checks.GridCoefficients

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

def blockLinear (T : ℝ) (l : ℕ) (r : ℝ × ℝ) : Lone T →ₗ[ℝ] Lone T where
  toFun X := ∑ j ∈ cells T l, coefficient T (step l) r j X • unitBlock T (step l) j
  map_add' _ _ := by simp only [map_add,add_smul,Finset.sum_add_distrib]
  map_smul' c X := by simp only [map_smul,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

lemma unit_smul (T h j) (c : ℝ) :
    ⇑(c • unitBlock T h j) =ᵐ[strip T] (cell h j).indicator (fun _ => c) := by
  filter_upwards [Lp.coeFn_smul c (unitBlock T h j),unitBlock_ae T h j] with z hz he
  by_cases hm : z ∈ cell h j <;> simp [hz,he,hm]

lemma blockLinear_ae (X : Lone T) (l r) :
    ⇑(blockLinear T l r X) =ᵐ[strip T] grid T l r (extend X) := by
  let a := fun j => coefficient T (step l) r j X
  have he : ∀ᵐ z ∂strip T, ∀ j, (a j • unitBlock T (step l) j) z =
      (cell (step l) j).indicator (fun _ => a j) z :=
    ae_all_iff.mpr fun j => unit_smul _ _ _ _
  refine (Lp.coeFn_fun_finsetSum (cells T l) (fun j => a j • unitBlock T (step l) j)).trans ?_
  unfold grid approx
  rw [blocks_sum (step_pos l)]
  filter_upwards [he] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hz j

lemma blockLinear_bound (X : Lone T) (l r) :
    ‖blockLinear T l r X‖ ≤ ‖X‖ := by
  have hi : Integrable (grid T l r (extend X)) := blocks_int (step_pos l) _ _
  rw [L1.norm_eq_integral_norm,← extend_mass X]
  refine le_trans (integral_congr_ae ((blockLinear_ae X l r).mono fun z hz =>
      (show ‖blockLinear T l r X z‖ = |grid T l r (extend X) z| by
        rw [hz,Real.norm_eq_abs]))).le ?_
  exact (integral_mono_measure (strip_le T) (ae_of_all _ fun _ => abs_nonneg _) hi.abs).trans
    (average_contraction (extend_int X) (step_pos l) _ _)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.unit_smul
#print axioms Manuscript.Mesh.blockLinear_ae
#print axioms Manuscript.Mesh.blockLinear_bound

