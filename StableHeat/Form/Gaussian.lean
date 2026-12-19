import StableHeat.Shooting.Continuity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

/-! The Gaussian norm and form used in the variational definition. -/
noncomputable section
namespace StableHeat.Form
open Set Real MeasureTheory ProbabilityTheory Filter Topology
variable {f v V : ℝ → ℝ}

abbrev m : Measure ℝ := gaussianReal 0 1
def Z : ℝ := (√(2 * π))⁻¹

lemma Z_pos : 0 < Z := by unfold Z; positivity

lemma density (x : ℝ) : gaussianPDFReal 0 1 x = Z * weight x := by
  simp [gaussianPDFReal_def,Z,weight]

lemma gaussian_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂m) = Z * ∫ x, weight x * f x := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp_rw [density,smul_eq_mul,mul_assoc,integral_const_mul]

lemma gaussian_integrable :
    Integrable f m ↔ Integrable (fun x => weight x * f x) volume := by
  unfold m
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, density, smul_eq_mul,mul_assoc]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr Z_pos.ne') _

lemma local_of_mem (hf : MemLp f 2 m) : LocallyIntegrable f volume := by
  have h := (gaussian_integrable.mp (hf.integrable (by norm_num))).locallyIntegrable
  have hc : Continuous fun x => (weight x)⁻¹ :=
    (show Continuous weight from continuous_iff_continuousAt.mpr
      fun x => (weight_deriv x).continuousAt).inv₀ (fun x => (weight_pos x).ne')
  have h' := h.continuous_mul hc
  simpa only [inv_mul_cancel_left₀ (weight_pos _).ne'] using h'

def normSq (f : ℝ → ℝ) : ℝ := ∫ x, f x ^ 2 ∂m
def integrand (V f v : ℝ → ℝ) (x : ℝ) : ℝ := 1/2 * v x ^ 2 + V x * f x ^ 2
def cost (V f v : ℝ → ℝ) : ℝ := ∫ x, integrand V f v x ∂m

structure Bounded (V : ℝ → ℝ) : Prop where
  continuous : Continuous V
  bound : ∀ x, |V x| ≤ V 0

lemma integrable_cost (hV : Bounded V) (hf : MemLp f 2 m) (hv : MemLp v 2 m) :
    Integrable (integrand V f v) m := by
  have hi : Integrable (fun x => f x ^ 2) m :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hj : Integrable (fun x => v x ^ 2) m :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  apply (hj.const_mul (1/2:ℝ)).add
  refine (hi.const_mul (V 0)).mono' (hV.continuous.aestronglyMeasurable.mul
    hi.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f x))]
  exact mul_le_mul_of_nonneg_right (hV.bound _) (sq_nonneg _)

lemma profile_bounded {a : ℝ} (P : Profile a) (he : Function.Even P.F) : Bounded P.W := by
  refine ⟨P.continuous_W,fun x => ?_⟩
  have e : P.F |x| = P.F x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,he]
  rw [abs_of_pos (P.W_pos x),Profile.W,Profile.W]
  apply mul_le_mul_of_nonneg_left _ (by linarith [P.range_a.1])
  simpa only [Profile.w,e] using P.w_anti (self_mem_Ici) (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)

end StableHeat.Form
