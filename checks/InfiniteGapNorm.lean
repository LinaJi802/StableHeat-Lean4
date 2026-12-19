import checks.RealAtomLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE

def gapNorm (a L s : ℝ) :=
  ⨆ z : ℝ, |s^(-p a)*StableHeat.F a (z/√s) - pointV a L s z|

variable {a L τ s : ℝ}

lemma gap_dominates (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (hs : 0 < s) (x y : ℝ) :
    infiniteTest a s y x - diracTest a L s y x ≤ gapNorm a L s := by
  unfold gapNorm
  refine (le_abs_self _).trans (le_ciSup (f := fun z =>
    |s^(-p a)*StableHeat.F a (z/√s) - pointV a L s z|) ?_ (x-y))
  obtain ⟨C,hC⟩ := ((top_data ha hs 0).toBB.sub (dirac_data ha hL.le hs 0).toBB).bound
  refine ⟨C,?_⟩
  rintro _ ⟨z,rfl⟩
  simpa only [infiniteTest,diracTest,sub_zero] using hC z

/-- The entire chain at lines 822–827. The last estimate needs no upper time cutoff. -/
theorem gap_scale (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∃ B > 0, ∀ s ≥ τ, ∀ b > 0,
      gapNorm a b⁻¹ s ≤ C * s^(-p a) * (b⁻¹*s^γ a)^(-q a (Lambda a)) ∧
      C * s^(-p a) * (b⁻¹*s^γ a)^(-q a (Lambda a)) ≤ B*b^q a (Lambda a) := by
  obtain ⟨C,hC,h⟩ := Projection.point_gap ha (d:=0) (by norm_num)
  let r := ρ a (Lambda a)
  have hp := one_lt_p ha
  have hr : 0 < r := (rates ha).1
  refine ⟨C,hC,C*τ^(-(p a+r)),by positivity,?_⟩
  intro s hs b hb
  have hs' := hτ.trans_le hs
  have hL := inv_pos.mpr hb
  constructor
  · apply ciSup_le
    intro z
    obtain ⟨hn,he⟩ := h _ (mul_pos hL (rpow_pos_of_pos hs' (γ a))) (z/√s)
    simp only [neg_zero,zero_mul,exp_zero,mul_one] at he
    rw [point_scaling ha hL.le hs',← mul_sub,abs_of_nonneg
      (mul_nonneg (rpow_nonneg hs'.le _) hn),mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (rpow_nonneg hs'.le _)
  rw [mul_rpow hL.le (rpow_nonneg hs'.le _),← rpow_mul hs'.le,mul_neg,gamma_q ha,
    inv_rpow hb.le,rpow_neg hb.le,inv_inv]
  calc
    _ = C*s^(-(p a+r))*b^q a (Lambda a) := by
      rw [neg_add,rpow_add hs']
      unfold r
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hτ hs (by linarith)) hC.le) (by positivity)

end Details

end Manuscript

#print axioms Manuscript.Details.gap_dominates
#print axioms Manuscript.Details.gap_scale

