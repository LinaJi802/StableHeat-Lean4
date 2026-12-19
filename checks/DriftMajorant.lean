import checks.LawByHessian

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

open Jet
variable {x j : Vec Bool} {d : ℝ}

lemma grad_four {D A b c C : ℝ} (hA : 0 ≤ A) (hb : |b| ≤ C) (hc : |c| ≤ C) :
    |q.grad D A (b-c) (b+c)| ≤ 4*C := by
  refine (q.grad_le _ _ _ hA).trans ?_
  linarith only [hb,hc,abs_sub b c,abs_add_le b c]

lemma shifted_dir_bound (he : 0 ≤ ε) (hx : 0 ≤ x) (j : Vec Bool) :
    |(shifted q ε).dir x j| ≤ 4*‖j‖ := by
  rw [shifted_dir]
  exact grad_four q (add_nonneg (add_nonneg (hx _) (hx _)) he)
    (norm_le_pi_norm j false) (norm_le_pi_norm j true)

lemma cut_dir_bound (hd : 0 < d) (hx : 0 ≤ x) (j : Vec Bool) (i : Bool) :
    |(cutoff d i).dir x j| ≤ ‖j‖ := by
  rw [cut_dir hd,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le (hx _))))).trans
    (norm_le_pi_norm j i)

lemma bounded_dir_bound (hd : 0 < d) (he : 0 ≤ ε) (hx : 0 ≤ x) (j : Vec Bool) :
    |(bounded q d ε).dir x j| ≤ 4*‖j‖ := by
  rw [bounded,diff_dir]
  exact grad_four q (add_nonneg (add_nonneg (cut_bounds hd hx _).1 (cut_bounds hd hx _).1) he)
    (cut_dir_bound hd hx j _) (cut_dir_bound hd hx j _)

lemma shifted_dir_limit (hx : 0 ≤ x) (hz : total x = 0 → j = 0) :
    Tendsto (fun n => (shifted q (mesh n)).dir x j) atTop (𝓝 ((shifted q 0).dir x j)) := by
  rcases (total_nn hx).eq_or_lt with h|h
  · simp [hz h.symm,shifted_dir,Tune.grad]
  have ht := (tendsto_nhdsWithin_iff.mp mesh_limit).1.const_add (total x)
  rw [add_zero] at ht
  simp only [shifted_dir,add_zero]
  exact q.grad_lim tendsto_const_nhds ht tendsto_const_nhds tendsto_const_nhds h

end StableHeat.Physical

#print axioms StableHeat.Physical.grad_four
#print axioms StableHeat.Physical.shifted_dir_bound
#print axioms StableHeat.Physical.cut_dir_bound
#print axioms StableHeat.Physical.bounded_dir_bound
#print axioms StableHeat.Physical.shifted_dir_limit

