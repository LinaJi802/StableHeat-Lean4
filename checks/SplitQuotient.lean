import checks.ClassicalHeat
import StableHeat.Heat.Subadd

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE
variable {a ε v t η L : ℝ} {f g : ℝ → ℝ}

theorem quotient_split (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hg : Data g) (he : 0 < ε) (ht : 0 ≤ t) (z : ℝ) :
    0 ≤ quotient a ε f g t z ∧
    quotient a ε f g t z ≤ ε⁻¹ * functionV a (fun w => ε*g w) t z ∧
    ε⁻¹ * functionV a (fun w => ε*g w) t z ≤ Heat.P t g z := by
  have hj := hg.scale he.le
  have hk : Data (perturbed f g ε) := hf.add hj
  refine ⟨(quotient_bounds ha hf hg he t z).1,?_,?_⟩
  · rcases ht.eq_or_lt with h|h
    · simp only [quotient, functionV_nonpos h.ge, perturbed, add_sub_cancel_left,
        div_eq_inv_mul, le_refl]
    have hr : datum (perturbed f g ε) =
        fun r w => datum f r w + datum (fun x => ε*g x) r w :=
      funext fun r => funext fun w => P_add hf.toBB hj.toBB r w
    have hw := hk.mild ha
    rw [hr] at hw
    rw [quotient, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (Heat.subadd ha (Free.of_function hf.toBB hf.nn) (Free.of_function hj.toBB hj.nn)
       (hf.mild ha) (hj.mild ha) hw h z).2.1 (inv_pos.mpr he).le
  · rw [inv_mul_le_iff₀ he, ← P_scale]
    exact hj.le ha t z

theorem quotient_heat (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hv : 0 < v) (he : 0 < ε) (ht : 0 ≤ t) (x z : ℝ) :
    quotient a ε f (heatTest v x) t z ≤ K (t+v) (x-z) := by
  have h : K (t+v) (z-x) = K (t+v) (x-z) := by
    simp only [K, show (z-x)^2 = (x-z)^2 by ring]
  exact (quotient_bounds ha hf (heatTest_data hv x) he t z).2.trans_eq
    ((P_K ht hv z x).trans h)

theorem quotient_tangent (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hg : Data g) (he : 0 < ε) (t z : ℝ) :
    let u := functionV a f t z
    let w := functionV a (perturbed f g ε) t z
    ε*a*u^(a-1)*quotient a ε f g t z = a*u^(a-1)*(w-u) ∧
    a*u^(a-1)*(w-u) ≤ w^a-u^a := by
  have hk : Data (perturbed f g ε) := hf.add (hg.scale he.le)
  refine ⟨?_,slope_convex ha.1 ((hf.sol ha t).nn z)
    (hf.ordered hk ha (perturbed_order hg he f) t z)⟩
  dsimp only [quotient]
  field_simp

theorem point_chain (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L)
    (hη : 0 < η) (ht : 0 < t) (y z : ℝ) :
    pointV a L (t+η) (z-y) = functionV a (pointV a L η) t (z-y) ∧
    functionV a (pointV a L η) t (z-y) = functionV a (diracTest a L η y) t z ∧
    functionV a (diracTest a L η y) t z ≤
      functionV a (fun w => L*heatTest η y w) t z := by
  refine ⟨by rw [point_flow ha hL hη ht],?_,?_⟩
  · simpa only [diracTest,neg_add_eq_sub] using! ((pointV_data ha hL hη).translate ha (-y) t z).symm
  · exact (dirac_data ha hL hη y).ordered ((heatTest_data hη y).scale hL)
      ha (fun w => (point_mild ha hL).within.le η hη (w-y)) t z

end Details

end Manuscript

#print axioms Manuscript.Details.quotient_split
#print axioms Manuscript.Details.quotient_heat
#print axioms Manuscript.Details.quotient_tangent
#print axioms Manuscript.Details.point_chain

