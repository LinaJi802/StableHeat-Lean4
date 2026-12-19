import StableHeat.Physical.Test

/-! Uniform first- and second-order bounds for the exponential cutoff. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Jump Jet
variable (q : Tune) {d ε : ℝ} {x j : Vec Bool}

lemma cut_val (d i x) : (cutoff d i).val x = (1-exp (-(d*x i)))/d := by
  simp [cutoff,coordinate,div_eq_inv_mul]
lemma cut_dir (hd : 0 < d) (i x j) :
    (cutoff d i).dir x j = exp (-(d*x i))*j i := by
  simp only [cutoff,coordinate,Test.smul_dir,Test.sub_dir,Test.const_dir]
  field_simp; ring

lemma cut_gen (hd : 0 < d) (i) : Generated (cutoff d i) :=
  ((Generated.const _).sub (coordinate_generated i hd.le)).scale _
lemma cut_bounds (hd : 0 < d) (hx : 0 ≤ x) (i) : (cutoff d i).val x ∈ Icc 0 (x i) := by
  rw [cut_val]
  refine ⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hd.le (hx i))))) hd.le,(div_le_iff₀ hd).mpr ?_⟩
  linarith only [add_one_le_exp (-(d*x i))]

lemma cut_diff (d i x j) :
    (cutoff d i).diff x j = exp (-(d*x i))*(cutoff d i).val j := by
  simp only [Test.diff,cut_val,Pi.add_apply,mul_add,neg_add,exp_add]; ring
lemma cut_step (hd : 0 < d) (hx : 0 ≤ x) (hj : 0 ≤ j) (i) :
    (cutoff d i).diff x j ∈ Icc 0 ‖j‖ := by
  rw [cut_diff]
  have hk := cut_bounds hd hj i
  exact ⟨mul_nonneg (exp_pos _).le hk.1,
    (mul_le_of_le_one_left hk.1 (exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hd.le (hx i))))).trans ((hk.2.trans (le_abs_self _)).trans (vec_bound j i))⟩

lemma cut_rem (hd : d ∈ Ioc (0:ℝ) 1) (hx : 0 ≤ x) (hj : 0 ≤ j) (i) :
    |(cutoff d i).rem x j| ≤ Jet.cost ‖j‖ := by
  have hp : 0 ≤ j i := hj i
  have he : (cutoff d i).rem x j = -(exp (-(d*x i))*Poisson.κ (d*j i)/d) := by
    rw [Test.rem,cut_diff,cut_val,cut_dir hd.1,Poisson.κ]
    have := hd.1
    field_simp; ring
  rw [he,abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le (Poisson.κ_nn _)) hd.1.le),
    div_le_iff₀ hd.1]
  refine (mul_le_of_le_one_left (Poisson.κ_nn _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hd.1.le (hx i))))).trans ((κ_cost (mul_nonneg hd.1.le hp)).trans ?_)
  have hl := (le_abs_self _).trans (vec_bound j i)
  have hm := cap_mono ((mul_le_of_le_one_left hp hd.2).trans hl)
  rw [Jet.cost,Jet.cost,mul_assoc,mul_comm ‖j‖]
  exact mul_le_mul hm (mul_le_mul_of_nonneg_left hl hd.1.le) (mul_nonneg hd.1.le hp)
    (cap_nn (norm_nonneg _))

lemma mesh_small (n) : mesh n ∈ Ioc (0:ℝ) 1 :=
  ⟨mesh_pos n,by rw [mesh,div_le_one (by positivity)]; simp⟩

lemma cut_lim (i x) : Tendsto (fun n => (cutoff (mesh n) i).val x) atTop (𝓝 (x i)) := by
  have ht := (tendsto_nhdsWithin_iff.mp mesh_limit).1
  have he := (Geometric.mval_limit mesh_pos ht 0 (x i)).sub ht
  simpa only [Geometric.mval,Geometric.value,neg_zero,exp_zero,zero_add,add_sub_cancel_left,
    one_mul,sub_zero,cut_val] using he
lemma cut_dlim (i x j) : Tendsto (fun n => (cutoff (mesh n) i).dir x j) atTop (𝓝 (j i)) := by
  have he := (((tendsto_nhdsWithin_iff.mp mesh_limit).1.mul_const (x i)).neg.rexp).mul_const (j i)
  simpa only [cut_dir (mesh_pos _),zero_mul,neg_zero,exp_zero,one_mul] using he

lemma bounded_gen (hd : 0 < d) (he : 0 < ε) : Generated (bounded q d ε) :=
  convex_gen q ((cut_gen hd _).sub (cut_gen hd _))
    (((cut_gen hd _).add (cut_gen hd _)).add (.const _)) he
      (fun _ hx => le_add_of_nonneg_left (add_nonneg (cut_bounds hd hx _).1 (cut_bounds hd hx _).1))

lemma sub_sum {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |s-t| ≤ s+t := by
  rw [abs_le]; constructor <;> linarith

lemma bounded_val (hd : 0 < d) (he : 0 ≤ ε) (hx : 0 ≤ x) :
    |(bounded q d ε).val x| ≤ x false+x true := by
  have h₁ := cut_bounds hd hx false
  have h₂ := cut_bounds hd hx true
  rw [bounded,diff_val,abs_of_nonneg (q.φ_nn _ _)]
  exact (q.φ_le _ (add_nonneg (add_nonneg h₁.1 h₂.1) he)).trans
    ((sub_sum h₁.1 h₂.1).trans (add_le_add h₁.2 h₂.2))
lemma shifted_bound (he : 0 ≤ ε) (hx : 0 ≤ x) :
    |(shifted q ε).val x| ≤ x false+x true := by
  rw [shifted_val,abs_of_nonneg (q.φ_nn _ _)]
  exact (q.φ_le _ (add_nonneg (add_nonneg (hx _) (hx _)) he)).trans (sub_sum (hx _) (hx _))

end StableHeat.Physical
