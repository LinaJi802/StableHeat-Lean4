import checks.Monotone
import StableHeat.Chain.Budget
import StableHeat.Chain.Variance
import StableHeat.Weight.Base

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
open ProbabilityTheory

lemma gaussian_domain :
    (0:ℝ) ∈ interior (integrableExpSet (fun x => x) Form.m) := by
  change (0:ℝ) ∈ interior (integrableExpSet (fun x => x) (gaussianReal 0 1))
  rw [integrableExpSet_fun_id_gaussianReal,interior_univ]
  exact mem_univ _

lemma gaussian_int (n : ℕ) : Integrable (fun x => x^n) Form.m :=
  integrable_pow_of_mem_interior_integrableExpSet gaussian_domain n

/-- Exact second and fourth moments from the Gaussian moment generating function. -/
lemma gaussian_even :
    (∫ y, y^2 ∂Form.m) = 1 ∧ (∫ y, y^4 ∂Form.m) = 3 := by
  let F := fun t : ℝ => exp (t^2/2)
  have hm : mgf (fun x => x) Form.m = F := by
    change mgf (fun x => x) (gaussianReal 0 1) = F
    rw [mgf_fun_id_gaussianReal]; simp [F]
  have df (x : ℝ) : HasDerivAt F (x * F x) x := by
    refine (((hasDerivAt_id' x).pow 2).div_const (2:ℝ)).exp.congr_deriv ?_
    dsimp [F]
    ring
  have h1 : deriv F = fun x => x * F x := funext fun x => (df x).deriv
  have h2 : iteratedDeriv 2 F = fun x => (1+x^2)*F x := by
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,h1]
    exact funext fun x => ((hasDerivAt_id' x).mul (df x)).deriv.trans (by ring)
  have h3 : iteratedDeriv 3 F = fun x => (3*x + x^3)*F x := by
    rw [iteratedDeriv_succ,h2]
    exact funext fun x => ((((hasDerivAt_id' x).pow 2).const_add 1).mul
      (df x)).deriv.trans (by dsimp;ring)
  have h4 : iteratedDeriv 4 F 0 = 3 := by
    rw [iteratedDeriv_succ,h3]
    exact (((((hasDerivAt_id' (0:ℝ)).const_mul (3:ℝ)).add
      ((hasDerivAt_id' _).pow 3)).mul (df _))).deriv.trans (by norm_num [F])
  have h₂ := iteratedDeriv_mgf_zero gaussian_domain 2
  have h₄ := iteratedDeriv_mgf_zero gaussian_domain 4
  rw [hm,h2] at h₂
  rw [hm,h4] at h₄
  exact ⟨by simpa [F] using h₂.symm,by simpa using h₄.symm⟩

def sqMark (ξ y : ℝ) := ENNReal.ofReal ((y-ξ)^2)
def fourthMark (ξ y : ℝ) := ENNReal.ofReal ((y-ξ)^4)

lemma heat_sq (ht : 0 ≤ t) (ξ x : ℝ) :
    positiveHeat t (sqMark ξ) x = sqMark ξ x + ENNReal.ofReal t := by
  let c := x-ξ
  have hi : Integrable (fun y => y) Form.m := by simpa using gaussian_int 1
  have he : (∫ y, y ∂Form.m) = 0 := integral_id_gaussianReal
  have h : (fun y => (x+√t*y-ξ)^2) =
      fun y => c^2 + 2*c*√t*y + t*y^2 := by
    funext y
    unfold c
    linear_combination y^2 * Real.sq_sqrt ht
  have h' : Integrable (fun y => (x+√t*y-ξ)^2) Form.m := by
    rw [h]
    exact ((integrable_const _).add (hi.const_mul _)).add ((gaussian_int 2).const_mul _)
  have hj : Integrable (fun y => c^2 + 2*c*√t*y) Form.m :=
    (integrable_const _).add (hi.const_mul _)
  unfold positiveHeat sqMark
  rw [← ofReal_integral_eq_lintegral_ofReal h' (ae_of_all _ fun _ => sq_nonneg _),h,
    integral_add hj ((gaussian_int 2).const_mul _),
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    he,gaussian_even.1,integral_const,probReal_univ,one_smul,mul_one,mul_zero,add_zero,
    ENNReal.ofReal_add (sq_nonneg _) ht]

lemma heat_fourth (ht : 0 ≤ t) (ξ : ℝ) :
    positiveHeat t (fourthMark ξ) ξ = ENNReal.ofReal (3*t^2) := by
  unfold positiveHeat fourthMark
  simp_rw [add_sub_cancel_left,mul_pow]
  rw [← ofReal_integral_eq_lintegral_ofReal ((gaussian_int 4).const_mul _)
    (ae_of_all _ fun _ => by positivity),integral_const_mul,gaussian_even.2,
    show √t ^ 4 = t^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt ht],mul_comm]

end StableHeat.Growth

#print axioms StableHeat.Growth.gaussian_even
#print axioms StableHeat.Growth.heat_sq
#print axioms StableHeat.Growth.heat_fourth

