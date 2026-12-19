import StableHeat.Jet.Contraction

/-! Uniform control of both the linear part and the small-jump remainder
along iterates of the quadratic contraction. -/
noncomputable section
namespace StableHeat.Jet.Attractor
open Real Set Filter Topology
variable {ι : Type*} [Fintype ι] {A B F : Test ι} {c M q L H U V : ℝ}

private lemma cross {X Y t : ℝ} (ht : 0 ≤ t)
    (hx : |X| ≤ U*cap t) (hy : |Y| ≤ V*cap t) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    |X*Y| ≤ U*V*cost t := by
  refine (abs_product hx hy).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (cap_sq ht) (mul_nonneg hu hv)

variable (h : Attractor A B c M q F) (ha : Bound U A) (hb : Bound V B)
  (hl : 0 ≤ L) (he : q*L+U+V*M = L)
include h ha hb hl he

lemma first (n : ℕ) (x : Vec ι) (hx : 0 ≤ x) (j : Vec ι) :
    |(iter A B c n).dir x j| ≤ L*‖j‖ := by
  induction n with
  | zero => simp only [iter,Test.const_dir,abs_zero]; positivity
  | succ n ih =>
    rw [iter,step_dir]
    have hg := h.interval n hx
    have hv : |(iter A B c n).val x| ≤ M := by rw [abs_of_nonneg hg.1]; exact hg.2
    refine (abs_sum (abs_product (h.coeff₂ n hx) ih)
      (abs_sum (ha.dir _ hx j) (abs_product (hb.dir _ hx j) hv))).trans_eq ?_
    linarith only [congrArg (fun v => v * ‖j‖) he]

lemma difference (n : ℕ) (x : Vec ι) (hx : 0 ≤ x) (j : Vec ι) (hj : 0 ≤ j) :
    |(iter A B c n).diff x j| ≤ L*cap ‖j‖ := by
  induction n with
  | zero =>
    simp only [iter,Test.diff,Test.const_val,sub_self,abs_zero]
    exact mul_nonneg hl (cap_nn (norm_nonneg _))
  | succ n ih =>
    rw [iter,step_diff]
    have hg := h.interval n (add_nonneg hx hj)
    have hv : |(iter A B c n).val (x+j)| ≤ M := by rw [abs_of_nonneg hg.1]; exact hg.2
    refine (abs_sum (abs_product (h.coeff hx (h.interval _ hx) hg) ih)
      (abs_sum (ha.diff _ hx _ hj) (abs_product (hb.diff _ hx _ hj) hv))).trans_eq ?_
    linarith only [congrArg (fun v => v * cap ‖j‖) he]

lemma remainder (hh : 0 ≤ H) (hi : q*H + U + V*M + V*L + c*(L*L) = H)
    (n : ℕ) (x : Vec ι) (hx : 0 ≤ x) (j : Vec ι) (hj : 0 ≤ j) :
    |(iter A B c n).rem x j| ≤ H*cost ‖j‖ := by
  induction n with
  | zero =>
    simp only [iter,Test.rem,Test.diff,Test.const_val,Test.const_dir,sub_self,abs_zero]
    exact mul_nonneg hh (cost_nn (norm_nonneg _))
  | succ n ih =>
    rw [iter,step_rem]
    have hg := h.interval n hx
    have hv : |(iter A B c n).val x| ≤ M := by rw [abs_of_nonneg hg.1]; exact hg.2
    have ht := h.difference ha hb hl he n x hx j hj
    have hu := cross (norm_nonneg j) (hb.diff _ hx _ hj) ht hb.nn hl
    have hw := abs_product (abs_of_nonneg h.cpos).le (cross (norm_nonneg j) ht ht hl hl)
    refine (abs_sum (abs_sum (abs_product (h.coeff₂ n hx) ih)
      (abs_sum (ha.rem _ hx _ hj) (abs_product (hb.rem _ hx _ hj) hv)))
      (abs_sum hu hw)).trans_eq ?_
    linarith only [congrArg (fun v => v * cost ‖j‖) hi]

omit hl he in
lemma bounded : ∃ C, ∀ n, Bound C (iter A B c n) := by
  let L := (U+V*M)/(1-q)
  let H := (U+V*M+V*L+c*(L*L))/(1-q)
  have hd := sub_pos.mpr h.ratio.2
  have hu := ha.nn
  have hv := hb.nn
  have hm := h.mpos
  have hc := h.cpos
  have hl : 0 ≤ L := by unfold L; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  have he : q*L + U + V*M = L := by
    linarith only [div_mul_cancel₀ (U+V*M) hd.ne']
  have hi : q*H + U + V*M + V*L + c*(L*L) = H := by
    linarith only [div_mul_cancel₀ (U+V*M+V*L+c*(L*L)) hd.ne']
  refine ⟨M+L+H,fun n => ⟨by positivity,fun x hx => ?_,fun x hx j => ?_,
    fun x hx j hj => ?_,fun x hx j hj => ?_⟩⟩
  · have hr := h.interval n hx
    rw [abs_of_nonneg hr.1]; linarith only [hr.2,hl,hh]
  · exact (h.first ha hb hl he n x hx j).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact (h.difference ha hb hl he n x hx j hj).trans
      (mul_le_mul_of_nonneg_right (by linarith) (cap_nn (norm_nonneg _)))
  · exact (h.remainder ha hb hl he hh hi n x hx j hj).trans
      (mul_le_mul_of_nonneg_right (by linarith) (cost_nn (norm_nonneg _)))

omit ha hb hl he in
theorem generated (hA : Generated A) (hB : Generated B) : Generated F := by
  obtain ⟨U,hu⟩ := hA.bound
  obtain ⟨V,hv⟩ := hB.bound
  obtain ⟨C,hc⟩ := h.bounded hu hv
  refine .limit (fun n => ?_) hc h.converges
  induction n with
  | zero => exact .const _
  | succ n ih => exact (hA.add (hB.mul ih)).add ((ih.mul ih).scale _)

end StableHeat.Jet.Attractor
