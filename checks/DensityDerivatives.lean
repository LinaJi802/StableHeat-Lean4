import checks.GaussianTails

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}

def firstG (E : Geometric.Ground a) (z : ℝ) := flux E z - z*G E z

lemma derivative_G (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (z : ℝ) :
    HasDerivAt (G E) (firstG E z) z := by
  apply ((weight_deriv z).mul (E.unit_classical (p_bounds ha).2 z).1).congr_deriv
  unfold firstG flux G
  ring

theorem density_derivatives (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (z : ℝ) :
    deriv (G E) z = flux E z - z*G E z ∧
    HasDerivAt (deriv (G E)) (fluxD E z - G E z - z*deriv (G E) z) z := by
  have he : deriv (G E) = firstG E := funext fun x => (derivative_G ha E x).deriv
  rw [he]
  refine ⟨rfl,?_⟩
  apply ((flux_derivative ha E z).sub ((hasDerivAt_id' z).mul
    (derivative_G ha E z))).congr_deriv
  ring

lemma first_two_abs (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) :
    |deriv (G E) x|+|deriv (deriv (G E)) x| ≤
      |fluxD E x| + (1+|x|)*|flux E x| + (1+|x|+x^2)*G E x := by
  obtain ⟨h₁,h₂⟩ := density_derivatives ha E x
  rw [h₂.deriv]
  have h := abs_sub (flux E x) (x*G E x)
  rw [← h₁,abs_mul,abs_of_pos (G_pos E x)] at h
  have hg := abs_sub (fluxD E x) (G E x)
  rw [abs_of_pos (G_pos E x)] at hg
  have he := abs_sub (fluxD E x-G E x) (x*deriv (G E) x)
  rw [abs_mul] at he
  have hk := mul_le_mul_of_nonneg_left h (abs_nonneg x)
  rw [mul_add,← mul_assoc |x| |x|,← sq,sq_abs] at hk
  linarith only [h,hg,he,hk]

lemma poly_exp (x : ℝ) :
    (1+x^2)*exp (-(3/8)*x^2) ≤ 8*exp (-(x^2)/(2*2)) := by
  have h : 1+x^2 ≤ 8*exp (x^2/8) := by linarith only [add_one_le_exp (x^2/8)]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add]
  congr 2
  ring

lemma poly_heat (C : ℝ) (hC : 0 < C) :
    ∃ D > 0, ∀ x : ℝ, C*(1+x^2)*exp (-(3/8)*x^2) ≤ D*K 2 x := by
  have hp : 0 < Form.Z / √2 := div_pos Form.Z_pos (by positivity)
  refine ⟨(C*8)/(Form.Z / √2),by positivity,fun x => ?_⟩
  rw [K,← mul_assoc ((C*8)/_),div_mul_cancel₀ _ hp.ne',mul_assoc,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (poly_exp x) hC.le

end Details

end Manuscript

#print axioms Manuscript.Details.density_derivatives
#print axioms Manuscript.Details.first_two_abs
#print axioms Manuscript.Details.poly_exp
#print axioms Manuscript.Details.poly_heat

