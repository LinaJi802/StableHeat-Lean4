import StableHeat.Jet.Basic

/-! Bounds for products and controlled limits of first jets. -/
noncomputable section
namespace StableHeat.Jet
open Real Filter Topology
variable {ι : Type*} [Fintype ι] {C D : ℝ} {F G : Test ι} {p : ℕ → Test ι}

structure Bound (C : ℝ) (F : Test ι) : Prop where
  nn : 0 ≤ C
  val : ∀ x, 0 ≤ x → |F.val x| ≤ C
  dir : ∀ x, 0 ≤ x → ∀ j, |F.dir x j| ≤ C*‖j‖
  diff : ∀ x, 0 ≤ x → ∀ j, 0 ≤ j → |F.diff x j| ≤ C*cap ‖j‖
  rem : ∀ x, 0 ≤ x → ∀ j, 0 ≤ j → |F.rem x j| ≤ C*cost ‖j‖

lemma abs_sum {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add h k)
lemma abs_product {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

namespace Bound

lemma mono (h : Bound C F) (hd : C ≤ D) : Bound D F :=
  ⟨h.nn.trans hd,fun _ hx => (h.val _ hx).trans hd,fun _ hx j =>
    (h.dir _ hx _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg j)),
    fun _ hx j hj => (h.diff _ hx _ hj).trans (mul_le_mul_of_nonneg_right hd (cap_nn (norm_nonneg j))),
    fun _ hx j hj => (h.rem _ hx _ hj).trans (mul_le_mul_of_nonneg_right hd (cost_nn (norm_nonneg j)))⟩

lemma const (c : ℝ) : Bound |c| (Test.const (ι := ι) c) := by
  refine ⟨abs_nonneg _,fun _ _ => le_rfl,fun _ _ j => ?_,fun _ _ j _ => ?_,fun _ _ j _ => ?_⟩
  · simp; positivity
  · simp only [Test.diff,Test.const_val,sub_self,abs_zero]; exact mul_nonneg (abs_nonneg _)
      (cap_nn (norm_nonneg _))
  · simp only [Test.rem,Test.diff,Test.const_val,Test.const_dir,sub_self,abs_zero]
    exact mul_nonneg (abs_nonneg _) (cost_nn (norm_nonneg _))

lemma add (h : Bound C F) (k : Bound D G) : Bound (C+D) (F+G) := by
  refine ⟨add_nonneg h.nn k.nn,fun _ hx => abs_sum (h.val _ hx) (k.val _ hx),
    fun x hx j => ?_,fun x hx j hj => ?_,fun x hx j hj => ?_⟩
  · rw [add_mul]; exact abs_sum (h.dir _ hx _) (k.dir _ hx _)
  · rw [add_mul,show (F+G).diff x j = F.diff x j + G.diff x j by
      simp only [Test.diff,Test.add_val]; ring]
    exact abs_sum (h.diff _ hx _ hj) (k.diff _ hx _ hj)
  · rw [add_mul,Test.rem_add]
    exact abs_sum (h.rem _ hx _ hj) (k.rem _ hx _ hj)

lemma scale (h : Bound C F) (c : ℝ) : Bound (|c| * C) (c • F) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn,fun _ hx => abs_product le_rfl (h.val _ hx),
    fun x hx j => ?_,fun x hx j hj => ?_,fun x hx j hj => ?_⟩
  · rw [mul_assoc]; exact abs_product le_rfl (h.dir _ hx _)
  · rw [mul_assoc,show (c • F).diff x j = c*F.diff x j by
      simp only [Test.diff,Test.smul_val,mul_sub]]
    exact abs_product le_rfl (h.diff _ hx _ hj)
  · rw [mul_assoc,Test.rem_smul]
    exact abs_product le_rfl (h.rem _ hx _ hj)

lemma cross (h : Bound C F) (k : Bound D G) {x j : Vec ι} (hx : 0 ≤ x) (hj : 0 ≤ j) :
    |F.diff x j * G.diff x j| ≤ C*D*cost ‖j‖ := by
  refine (abs_product (h.diff _ hx _ hj) (k.diff _ hx _ hj)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (cap_sq (norm_nonneg _)) (mul_nonneg h.nn k.nn)

lemma mul (h : Bound C F) (k : Bound D G) : Bound (3*C*D) (F*G) := by
  have hc := mul_nonneg h.nn k.nn
  refine ⟨by have := h.nn; have := k.nn; nlinarith,
    fun x hx => (abs_product (h.val _ hx) (k.val _ hx)).trans (by nlinarith),
    fun x hx j => ?_,fun x hx j hj => ?_,fun x hx j hj => ?_⟩
  · refine (abs_sum (abs_product (h.val _ hx) (k.dir _ hx j))
      (abs_product (k.val _ hx) (h.dir _ hx j))).trans ?_
    linarith only [mul_nonneg hc (norm_nonneg j)]
  · rw [show (F*G).diff x j = F.val (x+j)*G.diff x j + G.val x*F.diff x j by
      simp only [Test.diff,Test.mul_val]; ring]
    refine (abs_sum (abs_product (h.val _ (add_nonneg hx hj)) (k.diff _ hx _ hj))
      (abs_product (k.val _ hx) (h.diff _ hx _ hj))).trans ?_
    linarith only [mul_nonneg hc (cap_nn (norm_nonneg j))]
  · rw [Test.rem_mul]
    refine (abs_sum (abs_sum (abs_product (h.val _ hx) (k.rem _ hx _ hj))
      (abs_product (k.val _ hx) (h.rem _ hx _ hj))) (h.cross k hx hj)).trans_eq ?_
    ring

lemma limit (hb : ∀ n, Bound C (p n)) (h : Test.Converges p F) : Bound C F := by
  refine ⟨(hb 0).nn,fun _ hx => le_of_tendsto' (h.value _ hx).abs fun n => (hb n).val _ hx,
    fun _ hx j => le_of_tendsto' (h.deriv _ hx j).abs fun n => (hb n).dir _ hx j,
    fun _ hx _ hj => ?_,fun _ hx _ hj => le_of_tendsto' (h.remainder hx hj).abs
      fun n => (hb n).rem _ hx _ hj⟩
  exact le_of_tendsto' ((h.value _ (add_nonneg hx hj)).sub (h.value _ hx)).abs
    fun n => (hb n).diff _ hx _ hj

end Bound
end StableHeat.Jet
