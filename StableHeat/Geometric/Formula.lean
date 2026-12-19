import StableHeat.Geometric.Weight

/-! Identification of the squared loss with the formulas for J and H
in the manuscript, including the prescribed zero case. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open scoped ENNReal
variable {a : ℝ} {b c : ℝ → ℝ} {x y s t : ℝ}

def jumpRatio (E : Ground a) (b : ℝ → ℝ) (z : ℝ × ℝ) :=
  exp (-hit a (F a) b z) * (1 + hit a (G E) b z / pair b (G E))
def prefactor (E : Ground a) (b c : ℝ → ℝ) :=
  exp (-(pair b (F a)+pair c (F a))/2) * √(pair b (G E)*pair c (G E))
def square (E : Ground a) (b c : ℝ → ℝ) (z) :=
  (√(jumpRatio E b z) - √(jumpRatio E c z))^2

lemma increment_ratio (x s t : ℝ) (hy : 0 < y) :
    value (x+s) (y+t) = value x y * (exp (-s) * (1+t/y)) := by
  unfold value
  rw [neg_add,exp_add]
  field_simp

lemma sqrt_value (hs : 0 ≤ s) (_ht : 0 ≤ t) (x y) :
    √(value x s) * √(value y t) = exp (-(x+y)/2) * √(s*t) := by
  rw [value,value,sqrt_mul (exp_pos _).le,sqrt_mul (exp_pos _).le,
    mul_mul_mul_comm,← sqrt_mul (exp_pos _).le,← exp_add,← neg_add,sqrt_mul hs]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le,← exp_add,add_halves]

lemma formula (E : Ground a) (hb : 0 < pair b (G E)) (hc : 0 < pair c (G E)) (z) :
    2 * toll a (F a) (G E) b c z = prefactor E b c * square E b c z := by
  simp only [toll,defect,m,coords,spike,Pi.add_apply,Bool.false_eq_true,ite_true,ite_false]
  rw [increment_ratio _ _ _ hb,increment_ratio _ _ _ hc,gap_ratio
    (show 0 < value (pair b (F a)) (pair b (G E)) from mul_pos (exp_pos _) hb)
    (show 0 < value (pair c (F a)) (pair c (G E)) from mul_pos (exp_pos _) hc),sqrt_value hb.le hc.le]
  rfl

theorem H_formula (E : Ground a) (hb : 0 < pair b (G E)) (hc : 0 < pair c (G E)) :
    H E b c = ENNReal.ofReal (prefactor E b c) *
      ∫⁻ z, ENNReal.ofReal (square E b c z) ∂spatial a := by
  rw [H,rate,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z => by
    rw [formula E hb hc,ENNReal.ofReal_mul (show 0 ≤ prefactor E b c by unfold prefactor; positivity)]

theorem H_zero (E : Ground a) (h : pair b (G E) * pair c (G E) = 0) :
    H E b c = 0 := by
  rcases mul_eq_zero.mp h with hh|hh <;> simp [H,rate,toll,defect,m,coords,value,hh]

end StableHeat.Geometric
