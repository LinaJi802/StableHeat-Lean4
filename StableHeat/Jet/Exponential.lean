import StableHeat.Jet.Bound

/-! Exponential tests and their exact increments. -/
noncomputable section
namespace StableHeat.Jet
open Real Filter Topology Poisson
variable {ι : Type*} [Fintype ι] {l x j : Vec ι} {t K : ℝ}

def dot (l x : Vec ι) := ∑ i, l i * x i
def expon (l : Vec ι) : Test ι :=
  ⟨fun x => exp (-dot l x),fun x j => -(exp (-dot l x)*dot l j)⟩

lemma dot_add (l x y : Vec ι) : dot l (x+y) = dot l x + dot l y := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma add_dot (l m x : Vec ι) : dot (l+m) x = dot l x + dot m x := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma dot_nn (hl : 0 ≤ l) (hx : 0 ≤ x) : 0 ≤ dot l x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (hx i)

lemma vec_bound (x : Vec ι) (i : ι) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i

lemma dot_bound (hl : 0 ≤ l) (x : Vec ι) : |dot l x| ≤ (∑ i, l i)*‖x‖ := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (hl i)]
  exact mul_le_mul_of_nonneg_left (vec_bound _ _) (hl i)

lemma expon_mul (l m : Vec ι) : expon l * expon m = expon (l+m) := by
  ext <;> simp only [Test.mul_val,Test.mul_dir,expon,add_dot,neg_add,exp_add]; ring

lemma expon_zero : expon (0 : Vec ι) = Test.const 1 := by
  ext <;> simp [expon,dot]

lemma expon_diff (l x j : Vec ι) :
    (expon l).diff x j = exp (-dot l x)*(exp (-dot l j)-1) := by
  simp only [Test.diff,expon,dot_add,neg_add,exp_add]; ring
lemma expon_rem (l x j : Vec ι) :
    (expon l).rem x j = exp (-dot l x)*κ (dot l j) := by
  rw [Test.rem,expon_diff]
  simp only [κ,expon]; ring

lemma cap_mono {s t : ℝ} (h : s ≤ t) : cap s ≤ cap t := min_le_min_left _ h
lemma cap_scale (ht : 0 ≤ t) (hk : 0 ≤ K) : cap (K*t) ≤ (1+K)*cap t := by
  unfold cap
  rcases le_total 1 t with he|he
  · rw [min_eq_left he,mul_one]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hk)
  · rw [min_eq_right he,add_mul,one_mul]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left ht)

lemma cap_exp (ht : 0 ≤ t) : |exp (-t)-1| ≤ cap t := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  exact le_min (by linarith [exp_pos (-t)]) (by linarith [add_one_le_exp (-t)])

lemma κ_cost (ht : 0 ≤ t) : κ t ≤ cost t := by
  have he : (t+1)*exp (-t) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv]
    exact (div_le_one (exp_pos _)).mpr (add_one_le_exp t)
  unfold cost cap κ
  rcases le_total 1 t with hu|hu
  · rw [min_eq_left hu]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
  · rw [min_eq_right hu]
    have h := mul_le_mul_of_nonneg_right (show 1-exp (-t) ≤ t by linarith [add_one_le_exp (-t)]) ht
    linarith

lemma expon_bound (hl : 0 ≤ l) : ∃ C, Bound C (expon l) := by
  let L := ∑ i, l i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hl i
  have he {x} (hx : 0 ≤ x) : |exp (-dot l x)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]; exact neg_nonpos.mpr (dot_nn hl hx)
  let C := 1+L+L^2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun _ hx => (he hx).trans (by unfold C; nlinarith),
    fun x hx j => ?_,fun x hx j hj => ?_,fun x hx j hj => ?_⟩
  · simp only [expon,abs_neg,abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (he hx)).trans (dot_bound hl j)).trans
      (mul_le_mul_of_nonneg_right (show L ≤ C by unfold C; nlinarith) (norm_nonneg j))
  · rw [expon_diff,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (he hx)).trans ((cap_exp (dot_nn hl hj)).trans
      ((cap_mono ((le_abs_self _).trans (dot_bound hl j))).trans
        ((cap_scale (norm_nonneg j) hL).trans ?_)))
    exact mul_le_mul_of_nonneg_right (by unfold C; nlinarith) (cap_nn (norm_nonneg _))
  · rw [expon_rem,abs_mul,abs_of_nonneg (κ_nn _)]
    refine (mul_le_of_le_one_left (κ_nn _) (he hx)).trans ((κ_cost (dot_nn hl hj)).trans
      ((cost_mono (dot_nn hl hj) ((le_abs_self _).trans (dot_bound hl j))).trans
        ((cost_scale (norm_nonneg j) hL).trans ?_)))
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (cost_nn (norm_nonneg _))

end StableHeat.Jet
