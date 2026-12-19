import checks.StoppedCost
import checks.SingleGenerator
import StableHeat.Secant.Slopes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}

def summed (δ : ℝ) (f g : Surface) (s x : ℝ) := f s x + δ*g s x
def combined (a δ : ℝ) (f g : Surface) := summed δ (drift₁ a f) (drift₂ a f g)

lemma inputs_sum (hi : Geometric.Inputs a f g) (hd : 0 ≤ δ) :
    Dynkin.Flow (summed δ f g) (combined a δ f g) := by
  let U : Bool → Surface := fun i => if i then g else f
  let D : Bool → Surface := fun i => if i then drift₂ a f g else drift₁ a f
  let l : Bool → ℝ := fun i => if i then δ else 1
  have h (i : Bool) : Dynkin.Flow (U i) (D i) := by
    cases i
    · exact hi.fst
    exact hi.snd
  have he (f g : Surface) : Ito.combo l (fun i => if i then g else f) = summed δ f g := by
    ext r y
    simp [Ito.combo, summed,l,add_comm]
  rw [combined,← he,← he]
  exact Ito.combo_flow (l := l) h (fun i => by cases i; exact zero_le_one; exact hd)

/-- A pointwise error bound uniform down to the zero set of the base. -/
lemma first_error (ha : a ∈ Ioo (1:ℝ) 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x+y)^a - (x^a + a*x^(a-1)*y) ∧
    (x+y)^a - (x^a + a*x^(a-1)*y) ≤ a*y^a := by
  have he := le_add_of_nonneg_right (a := x) hy
  have hs := Mix.slope_id ha hx he
  rw [add_sub_cancel_left] at hs
  obtain ⟨hl,hu⟩ := Mix.slope_bounds ha hx he
  have hc := Heat.diff_power ha hx he
  rw [add_sub_cancel_left] at hc
  constructor
  · linarith only [hs,mul_le_mul_of_nonneg_right hl hy]
  rw [Heat.rpow_split ha.1 hy]
  have hk := mul_le_mul_of_nonneg_left hc (zero_lt_one.trans ha.1).le
  linarith only [hs,mul_le_mul_of_nonneg_right hu hy,mul_le_mul_of_nonneg_right hk hy]

lemma perturb_remainder (ha : a ∈ Ioo (1:ℝ) 2) (hi : Geometric.Inputs a f g)
    (hd : 0 ≤ δ) (hb : ∀ r z, |g r z| ≤ B) (r z : ℝ) :
    0 ≤ (summed δ f g r z)^a - combined a δ f g r z ∧
    (summed δ f g r z)^a - combined a δ f g r z ≤ a * δ^a * B^a := by
  have hn := hi.snd.nn r z
  have hu := (le_abs_self _).trans (hb r z)
  have hp := zero_lt_one.trans ha.1
  have hh := first_error ha (hi.fst.nn r z) (mul_nonneg hd hn)
  have he : combined a δ f g r z =
      f r z ^ a + a * f r z ^ (a-1) * (δ*g r z) := by
    unfold combined summed drift₁ drift₂ raise Geometric.linear
    ring
  rw [he]
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [mul_rpow hd hn, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hn hu hp.le) (by positivity)

end Details

end Manuscript

#print axioms Manuscript.Details.inputs_sum
#print axioms Manuscript.Details.first_error
#print axioms Manuscript.Details.perturb_remainder

