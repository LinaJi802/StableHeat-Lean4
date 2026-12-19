import checks.PolynomialRecurrence
import StableHeat.Cert.Enclosure

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cert
variable {a w x : ℝ} {A W : ℤ} {b : Bool} {n k : ℕ} {Y D Z : Cert.Box}

open Polynomial

theorem prefix_evaluation (n : ℕ) (f : ℕ → ℝ) (θ : ℝ) :
    (prefixPoly n f).eval θ = ∑ j ∈ Finset.range (n+1), f j*θ^j := by
  simp [prefixPoly,eval_finsetSum]

theorem polynomial_substitution (a x θ : ℝ) (z : ℕ → Vec) (n : ℕ) (i : Coord) :
    (shotPoly a x z n i).eval θ =
      Cert.rhs a (x+step*θ) (fun k => ∑ j ∈ Finset.range (n+1), z j k*θ^j) i := by
  simp_rw [shot_evaluation,prefix_evaluation]

theorem interval_recurrence (P : Curve a w) (ha : Represents A a)
    {X₀ : I} (hx : X₀.Holds x) (ht : x ∈ window)
    (hn : ‖P.y x‖ < cutoff) {B : ℕ → Cert.Box}
    (h : ∀ j ≤ n, (B j).Holds (P.coeff x j)) :
    (nextCoeff A X₀ B n).Holds
      (fun i => step/((n:ℝ)+1) * (shotPoly a x (P.coeff x) n i).coeff n) := by
  intro i
  dsimp only
  rw [← (polynomial_recurrence P ht hn).2 n i]
  exact P.nextCoeff_holds ha hx ht hn h i

theorem all_coefficients (P : Curve a w) (ha : Represents A a)
    {X₀ : I} (hx : X₀.Holds x) (ht : x ∈ window)
    (hn : ‖P.y x‖ < cutoff) (hy : Y.Holds (P.y x)) (n : ℕ) :
    (coeffs A X₀ Y n).size = n+1 ∧
    ∀ j ≤ n, (lookup (coeffs A X₀ Y n) j).Holds
      (fun i => iteratedDeriv j (P.atCoord i) x * step^j / j.factorial) :=
  P.coeffs_holds ha hx ht hn hy n

end Details

end Manuscript

#print axioms Manuscript.Details.prefix_evaluation
#print axioms Manuscript.Details.polynomial_substitution
#print axioms Manuscript.Details.interval_recurrence
#print axioms Manuscript.Details.all_coefficients

