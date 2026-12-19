import checks.StableOperatorCore
import checks.ConjugatedEquation
import checks.RemainderIntegral
import checks.WeightedDeficit
import checks.SecantContinuity
import checks.ProfileParameterC2

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
def H (a t : ℝ) := conjugate (deficit a t)
def massAt (a t : ℝ) := exp (t*γ a)
def Hdot (a t x : ℝ) :=
  exp (x^2/2) * -(Mix.B a (massAt a t) Mix.zero 1 x * (massAt a t * γ a))

lemma input (ha : a ∈ Ioo (1:ℝ) 2) (t) : Mix.Input a (massAt a t) Mix.zero :=
  ⟨ha,(exp_pos _).le,Mix.data_zero⟩

lemma mass_slope (a t) : HasDerivAt (massAt a) (massAt a t * γ a) t := by
  simpa [massAt] using! ((hasDerivAt_id' t).mul_const (γ a)).exp

theorem H_deriv (ha : a ∈ Ioo (1:ℝ) 2) (t x : ℝ) :
    HasDerivAt (fun v => H a v x) (Hdot a t x) t := by
  have he := (input ha t).differentiate_by_series (exp_pos _) zero_lt_one x
  simp_rw [Mix.Y_zero] at he
  exact (((he.comp t (mass_slope a t)).const_sub (StableHeat.F a x)).const_mul (exp (x^2/2)))

lemma one_slice {G : SpaceTime} (hc : ∀ x, ContinuousAt (uncurry G) (1,x)) : Continuous (G 1) :=
  continuous_iff_continuousAt.mpr fun x => (hc x).comp_of_eq
    (show ContinuousAt (fun u : ℝ => ((1:ℝ),u)) x from continuousAt_const.prodMk continuousAt_id) rfl

lemma Hdot_continuous (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) : Continuous (Hdot a t) := by
  have hb : Continuous (Mix.B a (massAt a t) Mix.zero 1) :=
    one_slice (G := Mix.B a (massAt a t) Mix.zero) ((input ha t).B_cont (exp_pos _) zero_lt_one)
  unfold Hdot
  fun_prop

theorem H_equation (ha : a ∈ Ioo (1:ℝ) 2) (t x : ℝ) :
    Hdot a t x = γ a * H a t x - killed a (H a t) x + remainder a t x * H a t x :=
  (H_deriv ha t x).unique (transformed_equation ha t x)

end Projection

end Manuscript

#print axioms Manuscript.Projection.H
#print axioms Manuscript.Projection.massAt
#print axioms Manuscript.Projection.Hdot
#print axioms Manuscript.Projection.input
#print axioms Manuscript.Projection.mass_slope
#print axioms Manuscript.Projection.H_deriv
#print axioms Manuscript.Projection.Hdot_continuous
#print axioms Manuscript.Projection.H_equation

