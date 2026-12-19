import StableHeat.Past.Calculus

/-! Uniform jets for removing a positive denominator cutoff. -/
noncomputable section
namespace StableHeat.Jet
open Real Filter Topology Poisson Set MeasureTheory
variable {ι : Type*} [Fintype ι] {δ : ℝ} {l m x j : Vec ι}


def frac (δ y : ℝ) := exp (-y)/(δ+exp (-y))
def fade (δ : ℝ) (l : Vec ι) : Test ι :=
  ⟨fun x => frac δ (dot l x),
    fun x j => -(frac δ (dot l x)*(1-frac δ (dot l x))*dot l j)⟩

lemma frac_unit (h : 0 < δ) (y : ℝ) : frac δ y ∈ Icc 0 1 :=
  ⟨by unfold frac; positivity,(div_le_one (by positivity : 0 < δ+exp (-y))).mpr
    (le_add_of_nonneg_left h.le)⟩

lemma frac_step (h : 0 < δ) (x j : ℝ) :
    frac δ (x+j)-frac δ x = frac δ x * (1-frac δ (x+j)) * (exp (-j)-1) := by
  simp only [frac,neg_add,exp_add]
  field_simp
  ring

lemma frac_prod (h : 0 < δ) (x y) : |frac δ x * (1-frac δ y)| ≤ 1 := by
  have hx := frac_unit h x
  have hy := frac_unit h y
  rw [abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hy.2))]
  exact (mul_le_of_le_one_right hx.1 (sub_le_self _ hy.1)).trans hx.2

lemma frac_diff (h : 0 < δ) (x : ℝ) {j : ℝ} (hj : 0 ≤ j) :
    |frac δ (x+j)-frac δ x| ≤ cap j := by
  rw [frac_step h]
  exact (abs_product (frac_prod h _ _) (cap_exp hj)).trans_eq (one_mul _)

lemma frac_rem (h : 0 < δ) (x : ℝ) {j : ℝ} (hj : 0 ≤ j) :
    |frac δ (x+j)-frac δ x - -(frac δ x*(1-frac δ x)*j)| ≤ 2*cost j := by
  have hb := (frac_unit h x)
  have he := abs_product (frac_prod h x (x+j))
    (show |κ j| ≤ cost j by rw [abs_of_nonneg (κ_nn _)]; exact κ_cost hj)
  have hf := abs_product (abs_product
    (show |frac δ x| ≤ 1 by rw [abs_of_nonneg hb.1]; exact hb.2)
    (frac_diff h x hj)) (show |j| ≤ j from (abs_of_nonneg hj).le)
  rw [show frac δ (x+j)-frac δ x - -(frac δ x*(1-frac δ x)*j) =
      frac δ x*(1-frac δ (x+j))*κ j + frac δ x*(frac δ (x+j)-frac δ x)*j by
    conv_lhs => lhs; rw [frac_step h]
    unfold κ; ring]
  refine (abs_sum he hf).trans_eq ?_
  rw [one_mul,one_mul, two_mul]; rfl

lemma fade_bound (h : 0 < δ) (hl : 0 ≤ l) :
    Bound (2*(1+(∑ i, l i)+(∑ i, l i)^2)) (fade δ l) := by
  let L := ∑ i, l i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hl i
  have hi {j} (hj : 0 ≤ j) : dot l j ≤ L * ‖j‖ :=
    (le_abs_self _).trans (dot_bound hl j)
  change Bound (2*(1+L+L^2)) _
  refine ⟨by positivity,fun x _ => ?_,fun x _ j => ?_,fun x _ j hj => ?_,fun x _ j hj => ?_⟩
  · have hh := frac_unit h (dot l x)
    simp only [fade,abs_of_nonneg hh.1]; nlinarith [hh.2]
  · simp only [fade,abs_neg]
    refine (abs_product (frac_prod h _ _) (dot_bound hl j)).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (by change L ≤ _; nlinarith) (norm_nonneg _)
  · simp only [Test.diff,fade,dot_add]
    refine (frac_diff h _ (dot_nn hl hj)).trans ((cap_mono (hi hj)).trans
      ((cap_scale (norm_nonneg j) hL).trans ?_))
    exact mul_le_mul_of_nonneg_right (by nlinarith) (cap_nn (norm_nonneg _))
  · simp only [Test.rem,Test.diff,fade,dot_add]
    refine (frac_rem h _ (dot_nn hl hj)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((cost_mono (dot_nn hl hj) (hi hj)).trans
      ((cost_scale (norm_nonneg _) hL).trans (mul_le_mul_of_nonneg_right
        (by linarith) (cost_nn (norm_nonneg _))))) (by norm_num)

lemma fade_value (l : Vec ι) (x) :
    Tendsto (fun n : ℕ => (fade ((n:ℝ)+1)⁻¹ l).val x) atTop (𝓝 1) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simp only [one_div] at h
  simpa [fade,frac] using! (tendsto_const_nhds (x := exp (-dot l x))).div
    (h.add_const (exp (-dot l x))) (by positivity)

lemma fade_limit (l : Vec ι) (F : Test ι) :
    Test.Converges (fun n : ℕ => fade ((n:ℝ)+1)⁻¹ l * F) F := by
  have hd (x j : Vec ι) :
      Tendsto (fun n : ℕ => (fade ((n:ℝ)+1)⁻¹ l).dir x j) atTop (𝓝 0) := by
    have he := fade_value l x
    simpa using! (((he.mul (he.const_sub 1)).mul_const (dot l j)).neg)
  exact ⟨fun x _ => by simpa using (fade_value l x).mul_const (F.val x),
    fun x _ j => by
      simpa using! ((fade_value l x).mul_const (F.dir x j)).add ((hd x j).const_mul (F.val x))⟩

end StableHeat.Jet
