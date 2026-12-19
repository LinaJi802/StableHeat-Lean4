import checks.RealizedGroundState

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

abbrev Flat := Lp ℝ 2 (volume : Measure ℝ)

def rootDensity (t : ℝ) := √Z * exp (-(t^2)/4)
def gauge (f : ℝ → ℝ) (t : ℝ) := rootDensity t * f t
def ungauge (f : ℝ → ℝ) (t : ℝ) := (rootDensity t)⁻¹ * f t

lemma root_pos (t : ℝ) : 0 < rootDensity t :=
  mul_pos (sqrt_pos_of_pos Z_pos) (exp_pos _)

lemma root_square (t : ℝ) : rootDensity t ^ 2 = Z * weight t := by
  rw [rootDensity,mul_pow,sq_sqrt Z_pos.le,sq,← Real.exp_add,weight]
  congr 2
  ring

lemma root_eq (t : ℝ) : rootDensity t = √(gaussianPDFReal 0 1 t) := by
  rw [Form.density,← root_square,sqrt_sq (root_pos t).le]

lemma root_smooth : ContDiff ℝ ∞ rootDensity := by unfold rootDensity; fun_prop

lemma root_deriv (t : ℝ) : HasDerivAt rootDensity (-(t/2)*rootDensity t) t := by
  refine ((((((hasDerivAt_id' t).pow 2).neg).div_const 4).exp).const_mul (√Z)).congr_deriv ?_
  simp only [rootDensity,Pi.neg_apply,Pi.pow_apply]
  ring

lemma inv_root_deriv (t : ℝ) :
    HasDerivAt (fun t => (rootDensity t)⁻¹) (t/2*(rootDensity t)⁻¹) t := by
  refine ((root_deriv t).inv (root_pos t).ne').congr_deriv ?_
  have := (root_pos t).ne'
  field_simp

@[simp] lemma gauge_ungauge (f : ℝ → ℝ) : gauge (ungauge f) = f :=
  funext fun t => mul_inv_cancel_left₀ (root_pos t).ne' _
@[simp] lemma ungauge_gauge (f : ℝ → ℝ) : ungauge (gauge f) = f :=
  funext fun t => inv_mul_cancel_left₀ (root_pos t).ne' _

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.root_square
#print axioms Manuscript.Sobolev.root_eq
#print axioms Manuscript.Sobolev.root_smooth
#print axioms Manuscript.Sobolev.root_deriv
#print axioms Manuscript.Sobolev.inv_root_deriv
#print axioms Manuscript.Sobolev.gauge_ungauge
#print axioms Manuscript.Sobolev.ungauge_gauge

