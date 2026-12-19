import StableHeat.Roll.Initial

/-! Scalar interpolation of the powers after the switch. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {n A : ℝ}

def chip (b c r x y L A : ℝ) := retain b r x * boost L A^c * y^b
def level (n : ℝ) := 9/20*n

lemma chip_nn (b c r) (hx : 0 ≤ x) (hy : 0 ≤ y) (L A) : 0 ≤ chip b c r x y L A :=
  mul_nonneg (mul_nonneg (retain_nn _ _ hx) (rpow_nonneg (boost_pos _ _).le _)) (rpow_nonneg hy _)

lemma chip_eq (b c) (he : r ≤ x) (hx : 0 < x) (hy : 0 < y) (L A) :
    chip b c r x y L A = exp (log x*(1-b)+log (boost L A)*c+log y*b) := by
  rw [chip,retain,ite_eq_left he,rpow_def_of_pos hx,rpow_def_of_pos (boost_pos _ _),
    rpow_def_of_pos hy,exp_add,exp_add]

lemma boost_log (L A) : log (boost L A) ≤ L := by
  simpa only [log_exp] using log_le_log (boost_pos L A) (boost_le L A)

lemma log_factor (hx : 0 < x) (hy : 0 < y) (h : y ≤ exp D*x) : log y ≤ D+log x := by
  simpa only [log_mul (exp_pos D).ne' hx.ne',log_exp] using log_le_log hy h

lemma chip_split (hx : 0 < x) (hy : 0 < y) (n r A) :
    chip (7/8) 1 r x y (level n) A ≤ exp (n/3)*y +
      exp (-n/10)*chip (1/2) 2 r x y (level n) A := by
  by_cases he : r ≤ x
  · rw [chip_eq _ _ he hx hy,chip_eq _ _ he hx hy,← exp_add]
    rw [show exp (n/3)*y = exp (n/3 + log y) by rw [exp_add,exp_log hy]]
    apply le_trans _ (max_le_add_of_nonneg (exp_pos _).le (exp_pos _).le)
    rw [le_max_iff,exp_le_exp,exp_le_exp]
    have hh := boost_log (level n) A
    unfold level at *
    by_cases hu : log x*(1-7/8)+log (boost (9/20*n) A)*1+log y*(7/8) ≤ n/3+log y
    · exact .inl hu
    · exact .inr (by linarith)
  · simp [chip,retain,he]; positivity

lemma chip_drag (hx : 0 < x) (hy : 0 < y) (hn : 0 ≤ n)
    (h : y ≤ exp (59/50*n)*x) (r A) :
    chip (7/8) 1 r x y (level n) A * drag (level n) A ≤
      exp (-n/200)*chip (1/2) 2 r x y (level n) A := by
  by_cases he : r ≤ x
  · rw [chip_eq _ _ he hx hy,chip_eq _ _ he hx hy,drag,
      show exp (-(level n))*boost (level n) A = exp (-(level n)+log (boost (level n) A))
        by rw [exp_add,exp_log (boost_pos _ _)],← exp_add,← exp_add,exp_le_exp]
    unfold level
    linarith only [hn,log_factor hx hy h]
  · simp [chip,retain,he]

lemma chip_relax (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) (r A) :
    chip (7/8) 1 r x y (level n) A ≤ exp 1 *
      chip (7/8) (1-1/n) r x y (level n) A := by
  by_cases he : r ≤ x
  · rw [chip_eq _ _ he hx hy,chip_eq _ _ he hx hy,← exp_add,exp_le_exp]
    have hh := boost_log (level n) A
    unfold level at *
    field_simp at hh ⊢
    linarith
  · simp [chip,retain,he]

lemma chip_drop (hx : 0 < x) (hy : 0 < y) (hn : 0 ≤ n) (hA : 0 ≤ A)
    (h : y ≤ exp (-n)*r) :
    chip (7/8) 1 r x y (level n) A ≤ 2*exp (-n/3)*chip (1/2) 2 r x y (level n) A := by
  by_cases he : r ≤ x
  · have hu := log_factor hx hy (h.trans (mul_le_mul_of_nonneg_left he (exp_pos _).le))
    have hh : 1/2 ≤ boost (level n) A := by
      rw [boost,← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hA),
        exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ level n by unfold level; positivity))]
    have hk := log_le_log (by norm_num) hh
    rw [log_div one_ne_zero (by norm_num),log_one] at hk
    rw [chip_eq _ _ he hx hy,chip_eq _ _ he hx hy,
      show (2:ℝ) * exp (-n/3) = exp (log 2 + -n/3) by rw [exp_add,exp_log (by norm_num)],
      ← exp_add,exp_le_exp]
    linarith only [hu,hk,hn]
  · simp [chip,retain,he]

end StableHeat.Growth
