import checks.Quotient

noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Linear
variable {a b h L : ℝ}

def cutoffConstant (a : ℝ) := max ((a-1)^(-p a)) Form.Z

lemma kernel_middle (hh : 0 < h) (hb : 0 < b) (a z : ℝ) :
    b⁻¹*K (2*h) z ≤ Form.Z*h^(-p a)*(h^γ a/b)*exp (-(z^2/(4*h))) := by
  have hz := Form.Z_pos
  rw [K,show 2*(2*h) = 4*h by ring,neg_div,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hz.le
    (sqrt_pos_of_pos hh) (sqrt_le_sqrt (by linarith : h ≤ 2*h))) (inv_pos.mpr hb).le).trans_eq
  have hq := power_half a hh
  rw [rpow_neg hh.le,← sqrt_eq_rpow] at hq
  rw [show Form.Z/√h = Form.Z*(√h)⁻¹ from div_eq_mul_inv _ _,hq]
  ring

/-- All three inequalities in (2.21). The last constant is displayed
separately since an enlargement is needed to absorb the logarithm. -/
theorem window_chain_bound (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hb : 0 < b)
    (hle : b ≤ h^γ a) (hl : 0 ≤ L) (x z : ℝ) :
    let Z := delta a (fun y => L*heatTest h x y) (fun y => b⁻¹*heatTest h x y) h z
    let A := min (((a-1)*h)^(-p a)) (b⁻¹*K (2*h) (z-x))
    let B := cutoffConstant a*h^(-p a)*min 1 (h^γ a/b * exp (-((z-x)^2)/(4*h)))
    0 < cutoffConstant a ∧ Z ≤ A ∧ A ≤ B ∧ B ≤
      (cutoffConstant a*(exp 1+1))*h^(-p a)*exp (-((z-x)^2)/(4*h*logWidth a h b)) := by
  dsimp only
  have hc : 0 < cutoffConstant a := lt_max_of_lt_right Form.Z_pos
  have hn : 0 < cutoffConstant a*h^(-p a) := mul_pos hc (rpow_pos_of_pos hh _)
  refine ⟨hc,(window_gaussian ha hh hb hle hl x z).1,?_,?_⟩
  · rw [mul_min_of_nonneg _ _ hn.le,mul_one]
    apply min_le_min
    · rw [mul_rpow (sub_nonneg.mpr ha.1.le) hh.le]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hh.le _)
    rw [neg_div,← mul_assoc]
    refine (kernel_middle hh hb a (z-x)).trans ?_
    gcongr
    exact le_max_right _ _
  have hs := log_cut ((one_le_div hb).mpr hle)
    (show 0 ≤ (z-x)^2/(4*h) by positivity) zero_le_one zero_le_one
    (min_le_left 1 (h^γ a/b * exp (-((z-x)^2/(4*h))))) (by rw [one_mul]; exact min_le_right _ _)
  rw [neg_div]
  apply (mul_le_mul_of_nonneg_left hs hn.le).trans_eq
  rw [logWidth,one_mul,← neg_div,div_div]
  ring

end StableHeat.SPDE

#print axioms StableHeat.SPDE.kernel_middle
#print axioms StableHeat.SPDE.window_chain_bound

