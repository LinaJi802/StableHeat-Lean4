import checks.RemainderIntegral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Form
variable {a l x B : ℝ}

lemma deficit_continuous (ha : a ∈ Ioo (1:ℝ) 2) (l : ℝ) :
    Continuous (deficit a l) :=
  continuous_iff_continuousAt.mpr fun x => (deficit_x ha l x).continuousAt

lemma deficit_nonneg (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) : 0 ≤ deficit a l x :=
  sub_nonneg.mpr (step_range ha l x).2

lemma conjugate_continuous (ha : a ∈ Ioo (1:ℝ) 2) (l : ℝ) :
    Continuous (conjugate (deficit a l)) :=
  (show Continuous (fun x : ℝ => exp (x^2/2)) by fun_prop).mul (deficit_continuous ha l)

/-- A Gaussian bound of rate 3/8 becomes a square-integrable bound
after conjugation. -/
lemma weight_square {d : ℝ} (hd : 0 ≤ d) (h : d ≤ B*exp (-(3/8)*x^2)) :
    weight x * (exp (x^2/2)*d)^2 ≤ B^2 * exp (-(1/4)*x^2) := by
  rw [mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h 2)
    (mul_nonneg (weight_pos x).le (sq_nonneg _))).trans_eq
  unfold weight
  rw [mul_pow,← exp_natCast_mul,← exp_natCast_mul,← exp_add,
    mul_left_comm,← exp_add]
  norm_num
  ring_nf
  simp

def squareNorm (a l : ℝ) := ∫ x, (conjugate (deficit a l) x)^2 ∂gaussianReal 0 1

theorem weighted_square (ha : a ∈ Ioo (1:ℝ) 2)
    (h : ∀ x, deficit a l x ≤ B*exp (-(3/8)*x^2)) :
    MemLp (conjugate (deficit a l)) 2 (gaussianReal 0 1) ∧
    squareNorm a l ≤ (Form.Z * ∫ x : ℝ, exp (-(1/4)*x^2)) * B^2 := by
  have hc := conjugate_continuous ha l
  have hb := (integrable_exp_neg_mul_sq (b := 1/4) (by norm_num)).const_mul (B^2)
  have hi : Integrable (fun x => weight x * (conjugate (deficit a l) x)^2) := by
    have hw : Continuous weight := continuous_iff_continuousAt.mpr
      fun x => (weight_deriv x).continuousAt
    apply hb.mono' (hw.mul (hc.pow 2)).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply,Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos _).le (sq_nonneg _))]
    exact weight_square (deficit_nonneg ha l x) (h x)
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (gaussian_integrable.mpr hi),?_⟩
  unfold squareNorm
  rw [gaussian_integral]
  have he := integral_mono hi hb fun x => weight_square (deficit_nonneg ha l x) (h x)
  rw [integral_const_mul] at he
  apply (mul_le_mul_of_nonneg_left he Form.Z_pos.le).trans_eq
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.weight_square
#print axioms Manuscript.Details.weighted_square

