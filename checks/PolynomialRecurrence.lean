import checks.PolynomialSeries

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cert Polynomial
variable {a w x T : ℝ} {n j i : ℕ} {f g : ℕ → ℝ}

lemma poly_const (c : ℝ) (j : ℕ) : (C c).coeff j = constJ c j := by simp [constJ,coeff_C]

lemma shot_coeff (a x : ℝ) (z : ℕ → Vec) (n : ℕ) (i : Coord) :
    (shotPoly a x z n i).coeff n = rhsJ a x z n i := by
  let Z (k : Coord) := prefixPoly n (fun j => z j k)
  fin_cases i
  · change (C (a-1) * ((Z 1 - timePoly x) * Z 0)).coeff n = (a-1)*Cert.conv _ _ n
    rw [coeff_C_mul]
    unfold Z
    congr 1
    exact polynomial_product (fun j hj => by rw [coeff_sub,prefix_coeff hj,time_coeff])
      (fun _ hj => prefix_coeff hj)
  · change (C (1-2/(a-1)) + C 2 * Z 0 + (timePoly x - Z 1)*Z 1).coeff n =
      constJ _ n + 2*z n 0 + Cert.conv _ _ n
    unfold Z
    rw [coeff_add,coeff_add,coeff_C_mul,poly_const,prefix_coeff le_rfl]
    congr 1
    exact polynomial_product (fun j hj => by rw [coeff_sub,time_coeff,prefix_coeff hj])
      (fun _ hj => prefix_coeff hj)
  · exact prefix_coeff (f := fun j => z j 3) le_rfl
  · change (timePoly x*Z 3 + C 2 * ((C a*Z 0-C 1)*Z 2)).coeff n =
      Cert.conv _ _ n + 2 * Cert.conv _ _ n
    unfold Z
    rw [coeff_add,coeff_C_mul]
    congr 1
    · exact polynomial_product (fun j _ => time_coeff x j) (fun _ hj => prefix_coeff hj)
    · congr 1
      exact polynomial_product (fun j hj => by rw [coeff_sub,coeff_C_mul,prefix_coeff hj,poly_const])
        (fun _ hj => prefix_coeff hj)

theorem polynomial_recurrence (P : Curve a w) (hx : x ∈ window) (hn : ‖P.y x‖ < cutoff) :
    P.coeff x 0 = P.y x ∧ ∀ n : ℕ, ∀ i : Coord,
      P.coeff x (n+1) i = step/((n:ℝ)+1) * (shotPoly a x (P.coeff x) n i).coeff n := by
  refine ⟨P.coeff_zero x,fun n i => ?_⟩
  rw [shot_coeff,P.recurrence hx hn,step]
  field_simp

end Details

end Manuscript

#print axioms Manuscript.Details.poly_const
#print axioms Manuscript.Details.shot_coeff
#print axioms Manuscript.Details.polynomial_recurrence

