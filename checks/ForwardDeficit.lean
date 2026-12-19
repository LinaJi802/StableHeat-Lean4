import checks.ForwardUnit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Shooting
variable {a A : ℝ}

lemma finite_upper (ha : a ∈ Ioo (1:ℝ) 2) (l L x : ℝ) (hL : 0 ≤ L) :
    pointV a (L*exp (γ a)) 1 x - stepU a (l+1) x ≤
      exp (p a) * (Form.Z / √(exp 1-1)) * ∫ y, deficit a l y := by
  have hi := pointV_data ha hL zero_lt_one
  have hj : Data (stepU a l) := pointV_data ha (exp_pos _).le zero_lt_one
  rw [advance_profile ha hL,advance_step ha,← mul_sub,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (le_max_left _ 0).trans
  exact (function_comparison ha hi.toBB hj.toBB hi.nn hj.nn (sub_pos.mpr unit_gt) _).trans
    (heat_to_l1 ha l L _ hL)

/-- First estimate of lines 667–670. -/
theorem one_unit_bound (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ l : ℝ, (⨆ x, |deficit a (l+1) x|) ≤ C*∫ y, |deficit a l y| := by
  refine ⟨exp (p a) * (Form.Z / √(exp 1-1)),
    mul_pos (exp_pos _) (div_pos Form.Z_pos (sqrt_pos_of_pos (sub_pos.mpr unit_gt))),?_⟩
  intro l
  apply ciSup_le
  intro x
  simp_rw [abs_of_nonneg (deficit_nonneg ha _ _)]
  have hl : Tendsto (fun L => pointV a (L*exp (γ a)) 1 x) atTop (𝓝 (StableHeat.F a x)) := by
    rw [F_eq ha]
    exact ((canonical a ha).point_limit (canonical_even ha) x).comp
      (tendsto_id.atTop_mul_const (exp_pos _))
  exact le_of_tendsto (hl.sub_const (stepU a (l+1) x))
    (eventually_atTop.2 ⟨0,fun L hL => finite_upper ha l L x hL⟩)

/-- The actual error has the full rate. The weaker half-rate is immediate. -/
theorem one_unit_error (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B > 0, ∀ l ≥ 0,
      maximumError a (l+1) ≤ B*exp (-errorRate a*l/2) := by
  obtain ⟨_,B,hB,h⟩ := uniform_error ha
  refine ⟨B,hB,fun l hl => (h _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) hB.le)⟩
  linarith only [error_pos ha, mul_nonneg (error_pos ha).le hl]

/-- Lines 678–681. The bound also holds before logarithmic time A. -/
theorem fixed_lag (ha : a ∈ Ioo (1:ℝ) 2) (A : ℝ) :
    ∃ C > 0, ∀ l x, deficit a l x ≤
      C*exp (-decayRate a*l)*exp (-exp A*x^2/(2*(exp A+1))) := by
  have hd : exp A / (2*(exp A+1)) < 1/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2*(exp A+1))]
    linarith
  obtain ⟨C,hC,h⟩ := deficit_decay ha hd
  refine ⟨C,hC,fun l x => (h l x).2.trans_eq ?_⟩
  congr 2
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.one_unit_bound
#print axioms Manuscript.Details.one_unit_error
#print axioms Manuscript.Details.fixed_lag

