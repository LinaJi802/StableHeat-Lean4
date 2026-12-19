import checks.GridAverage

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

lemma blocks_mass (hh : 0 < h) (S) (b : ℤ × ℤ → ℝ) :
    (∫ z, |blocks h S b z|) = ∑ j ∈ S, h^2 * |b j| := by
  let F (j) := (cell h j).indicator (fun _ => |b j|)
  have hi (j) : Integrable (F j) := (integrable_indicator_iff (cell_meas _ _)).mpr
    (integrableOn_const (cell_finite h j).ne)
  have he (z) : |blocks h S b z| = ∑ j ∈ S, F j z := by
    rw [← Finset.sum_apply,show (∑ j ∈ S, F j) =
      blocks h S (fun j => |b j|) from (blocks_sum hh S _).symm]
    unfold blocks
    split <;> simp
  simp_rw [he]
  rw [integral_finsetSum S (fun j _ => hi j)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [show F j = _ from rfl,integral_indicator (cell_meas _ _),setIntegral_const,
      measureReal_def,cell_volume hh,ENNReal.toReal_ofReal (sq_nonneg h),smul_eq_mul]

lemma average_bound (hh : 0 < h) (f r j) :
    h^2 * |average f h r j| ≤ ∫ z in cell h j, |f (z-r)| := by
  rw [average,abs_div,abs_of_pos (sq_pos_of_pos hh),mul_div_cancel₀ _ (sq_pos_of_pos hh).ne']
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := volume.restrict (cell h j)) (fun z => f (z-r))

theorem average_contraction (hf : Integrable f) (hh : 0 < h) (S r) :
    (∫ z, |approx h S r f z|) ≤ ∫ z, |f z| := by
  have hi : Integrable (fun z => |f (z-r)|) :=
    (measurePreserving_sub_right volume r).integrable_comp_of_integrable hf.abs
  have hd : Set.PairwiseDisjoint (S : Set (ℤ × ℤ)) (cell h) :=
    fun _ _ _ _ he => cell_disjoint hh he
  rw [approx,blocks_mass hh]
  refine (Finset.sum_le_sum (fun j _ => average_bound hh f r j)).trans ?_
  rw [← integral_biUnion_finset S (fun _ _ => cell_meas _ _) hd
    (fun _ _ => hi.integrableOn)]
  exact (setIntegral_le_integral hi (ae_of_all _ fun _ => abs_nonneg _)).trans_eq
    (integral_sub_right_eq_self (fun z => |f z|) r)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.blocks_mass
#print axioms Manuscript.Mesh.average_bound
#print axioms Manuscript.Mesh.average_contraction

