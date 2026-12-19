import checks.DiscountRule

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {b : ℝ} {j H g : ℝ → ℝ}
variable (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
include ha hc hb

lemma fade_speed (hv : v ≤ u) : 0 ≤ fadeRate a C b u v := by
  have hp := zero_lt_one.trans (one_lt_p ha)
  have h₁ := zero_lt_one.trans hb
  have h₂ := zero_lt_one.trans_le (denom_ge hc h₁ (sub_nonneg.mpr hv) a)
  have h₃ : 0 < fade a C b u v := exp_pos _
  unfold fadeRate lossRate ceilingRate
  positivity

lemma fade_bound (hv : v ≤ u)
    (hn : ∀ᵐ x ∂volume.restrict (Ioc s v), 0 ≤ j x) (hj : 0 ≤ j v) :
    |weightRate a C b u s j v| ≤ fadeRate a C b u v - chiRate (price a b) s j v := by
  have hp := price_pos hb a
  have hχ := chi_range hp hn
  have h₁ := fade_speed ha hc hb hv
  have h₂ : chiRate (price a b) s j v ≤ 0 := by
    unfold chiRate
    split
    · exact neg_nonpos.mpr (div_nonneg (add_nonneg zero_le_one hj) hp.le)
    exact le_rfl
  have hf : fade a C b u v ∈ Ioc 0 1 :=
    surv_range ha hc (zero_lt_one.trans hb) (sub_nonneg.mpr hv)
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg h₁ hχ.1),
    abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hf.1.le h₂),sub_eq_add_neg]
  exact add_le_add (mul_le_of_le_one_right h₁ hχ.2)
    (neg_le_neg ((one_mul _).symm.trans_le (mul_le_mul_of_nonpos_right hf.2 h₂)))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.fade_speed
#print axioms StableHeat.Growth.Sampling.Quadratic.fade_bound

