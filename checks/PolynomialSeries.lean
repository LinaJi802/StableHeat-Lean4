import StableHeat.Cert.Taylor
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cert Polynomial
variable {a w x T : ℝ} {n j i : ℕ} {f g : ℕ → ℝ}

def prefixPoly (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), C (f j) * X ^ j

def timePoly (x : ℝ) : ℝ[X] := C x + C step * X

lemma prefix_coeff (hj : j ≤ n) : (prefixPoly n f).coeff j = f j := by
  rw [prefixPoly,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_of_le hj,
    ite_true]

lemma time_coeff (x : ℝ) (j : ℕ) : (timePoly x).coeff j = timeJ x j := by
  rw [timePoly,coeff_add,coeff_C,coeff_C_mul_X,timeJ]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]

lemma polynomial_product {p q : ℝ[X]}
    (hp : ∀ j ≤ n, p.coeff j = f j) (hq : ∀ j ≤ n, q.coeff j = g j) :
    (p*q).coeff n = Cert.conv f g n := by
  rw [coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_map,Cert.conv]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact congrArg₂ (·*·) (hp j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (hq (n-j) (Nat.sub_le n j))

def shotPoly (a x : ℝ) (z : ℕ → Vec) (n : ℕ) : Coord → ℝ[X] :=
  let Z := fun i => prefixPoly n (fun j => z j i)
  let t := timePoly x
  ![C (a-1) * ((Z 1-t)*Z 0),
    C (1-2/(a-1)) + C 2 * Z 0 + (t-Z 1)*Z 1,
    Z 3,
    t*Z 3 + C 2 * ((C a*Z 0-C 1)*Z 2)]

theorem shot_evaluation (a x θ : ℝ) (z : ℕ → Vec) (n : ℕ) (i : Coord) :
    (shotPoly a x z n i).eval θ =
      Cert.rhs a (x+step*θ) (fun k => (prefixPoly n (fun j => z j k)).eval θ) i := by
  fin_cases i <;> simp [shotPoly,timePoly,Cert.rhs,mul_assoc]

end Details

end Manuscript

#print axioms Manuscript.Details.prefix_coeff
#print axioms Manuscript.Details.time_coeff
#print axioms Manuscript.Details.polynomial_product
#print axioms Manuscript.Details.shot_evaluation

