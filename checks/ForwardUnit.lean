import checks.FullDeficitRate

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Shooting
variable {a : ℝ}

lemma unit_gt : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one

lemma advance_profile (ha : a ∈ Ioo (1:ℝ) 2) {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    pointV a (L*exp (γ a)) 1 x =
      exp (p a) * functionV a (pointV a L 1) (exp 1-1) (√(exp 1)*x) := by
  have he := sqrt_pos_of_pos (exp_pos 1)
  rw [point_flow ha hL zero_lt_one (sub_pos.mpr unit_gt),sub_add_cancel,
    point_scaling ha hL (exp_pos _),mul_div_cancel_left₀ _ he.ne',
    ← exp_mul,← exp_mul,one_mul,one_mul,exp_neg,
    ← mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',one_mul]

lemma advance_step (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    stepU a (l+1) x =
      exp (p a) * functionV a (stepU a l) (exp 1-1) (√(exp 1)*x) := by
  rw [stepU,add_mul,one_mul,exp_add,advance_profile ha (exp_pos _).le]
  rfl

lemma deficit_l1 (ha : a ∈ Ioo (1:ℝ) 2) (l : ℝ) : Integrable (deficit a l) := by
  obtain ⟨C,_,h⟩ := (canonical a ha).above (3/8) (by norm_num) (by norm_num)
  have hi := (integrable_exp_neg_mul_sq (b:=3/8) (by norm_num)).const_mul C
  apply hi.mono' (deficit_continuous ha l).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (deficit_nonneg ha l x)]
  apply (sub_le_self _ (step_range ha l x).1).trans
  rw [F_eq ha]
  exact h x

lemma heat_to_l1 (ha : a ∈ Ioo (1:ℝ) 2) (l L x : ℝ) (hL : 0 ≤ L) :
    P (exp 1-1) (fun y => max (pointV a L 1 y - stepU a l y) 0) x ≤
      Form.Z / √(exp 1-1) * ∫ y, deficit a l y := by
  have hn := sub_pos.mpr unit_gt
  have hd : Data (stepU a l) := pointV_data ha (exp_pos _).le zero_lt_one
  have hL' := pointV_data ha hL zero_lt_one
  have hm : Measurable (fun y => max (pointV a L 1 y - stepU a l y) 0) := (hL'.meas.sub hd.meas).max (measurable_const (a:=(0:ℝ)))
  rw [P_density hm hn, ← integral_const_mul]
  have hb (y) : K (exp 1-1) (y-x)*max (pointV a L 1 y-stepU a l y) 0 ≤
      Form.Z / √(exp 1-1) * deficit a l y := by
    have he : pointV a L 1 y ≤ StableHeat.F a y := by
      rw [F_eq ha]
      simpa using (canonical a ha).dominates (canonical_even ha) hL zero_lt_one y
    exact mul_le_mul (K_bound hn _) (max_le (sub_le_sub_right he _) (deficit_nonneg ha _ _))
      (le_max_right _ _) (div_nonneg Form.Z_pos.le (sqrt_nonneg _))
  have hi := (deficit_l1 ha l).const_mul (Form.Z / √(exp 1-1))
  refine integral_mono (hi.mono' ?_ ?_) hi hb
  · exact ((K_meas.comp (measurable_const.prodMk (measurable_id.sub_const x))).mul
      hm).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (K_pos hn _).le (le_max_right _ _))]
  exact hb y

end Details

end Manuscript

#print axioms Manuscript.Details.advance_profile
#print axioms Manuscript.Details.advance_step
#print axioms Manuscript.Details.deficit_l1
#print axioms Manuscript.Details.heat_to_l1

