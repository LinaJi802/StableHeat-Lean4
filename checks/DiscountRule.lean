import checks.WeightRule

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

def reductionRate (C s : ℝ) (j : ℝ → ℝ) (v : ℝ) :=
  -C*reduction C s j v*consume j v

lemma discount_rule (hc : 0 ≤ C) (s u : ℝ) :
    WeightRule s u 1 (reduction C s) (reductionRate C s) := by
  have he (j) : reduction C s j s = 1 := by simp [reduction,Sampling.debit]
  refine ⟨he,⟨fun q => -C * exp (-(C*q.2.1)) * (1+q.2.2),by fun_prop,fun _ _ => rfl⟩,?_⟩
  intro t j ht _ hi hn
  have h : Scalar s t (reduction C s j) (reductionRate C s j) :=
    reduction_scalar hc ht hi hn
  refine ⟨h,?_⟩
  have hl : (fun x => |reductionRate C s j x|) =ᵐ[volume.restrict (Ioc s t)]
      (fun x => -(reductionRate C s j x)) := by
    filter_upwards [hn] with x hx
    exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (exp_pos _).le)
      (add_nonneg zero_le_one hx))
  rw [integral_congr_ae hl,integral_neg,h.integral ht,he]
  linarith only [show 0 < reduction C s j t from exp_pos _]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.discount_rule

