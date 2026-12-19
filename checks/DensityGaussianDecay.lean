import checks.DensityDerivatives

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}

lemma polynomial_abs (x : ℝ) :
    1+|x| ≤ 2*(1+x^2) ∧ 1+|x|+x^2 ≤ 2*(1+x^2) := by
  have h := sq_nonneg (|x|-1)
  rw [sub_sq,sq_abs] at h
  constructor <;> linarith [sq_nonneg x]

theorem density_gaussian_decay (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    ∃ C > 0, ∃ D > 0, ∀ x : ℝ,
      |deriv (G E) x|+|deriv (deriv (G E)) x| ≤ C*(1+x^2)*exp (-(3/8)*x^2) ∧
      C*(1+x^2)*exp (-(3/8)*x^2) ≤ D*K 2 x := by
  obtain ⟨A,hA,hg⟩ := G_gaussian E (d := 3/8) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hb⟩ := flux_gaussian ha E
  have hF := fluxBound_pos ha
  let C := fluxBound a * A + 2*B + 2*A
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨D,hD,h⟩ := poly_heat C hC
  refine ⟨C,hC,D,hD,fun x => ⟨(first_two_abs ha E x).trans ?_,h x⟩⟩
  let w := exp (-(3/8)*x^2)
  have hw : 0 < w := exp_pos _
  have h₁ : |fluxD E x| ≤ (1+x^2)*(fluxBound a*(A*w)) :=
    (fluxD_bound ha E x).trans ((mul_le_mul_of_nonneg_left (hg x) hF.le).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg x))))
  have h₂ := mul_le_mul (polynomial_abs x).1 ((flux_abs ha E x).trans (hb x))
    (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul (polynomial_abs x).2 (hg x) (G_pos E x).le (by positivity)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  unfold C w
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.polynomial_abs
#print axioms Manuscript.Details.density_gaussian_decay

