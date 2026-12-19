import checks.ConcavityIdentity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Geometric
variable {x y u v ε : ℝ}

def beforePair (x y ε : ℝ) := (x+ε,y+ε)
def jumpPair (x y u v : ℝ) := (u-x,v-y)
def jumpD (x y u v ε : ℝ) :=
  if 0 < (x+ε)*(y+ε) then
    1/2 * psi (x+ε) (y+ε) * (√((u+ε)/(x+ε))-√((v+ε)/(y+ε)))^2
  else 0

lemma jumpD_nn (x y u v ε) : 0 ≤ jumpD x y u v ε := by
  unfold jumpD psi
  split <;> positivity

lemma jumpD_gap (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ ε) (u v) :
    jumpD x y u v ε = gap (x+ε) (y+ε) (u+ε) (v+ε) := by
  rcases (add_nonneg hx he).eq_or_lt with h|h
  · simp [jumpD,← h]
  rcases (add_nonneg hy he).eq_or_lt with k|k
  · simp [jumpD,← k]
  rw [jumpD,ite_eq_left (mul_pos h k),ratio_loss h k]

theorem jump_loss (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 < ε) :
    let a := beforePair x y ε
    let d := jumpPair x y u v
    psi (a.1+d.1) (a.2+d.2) - psi a.1 a.2 -
      (Geometric.slope a.1 a.2*d.1 + Geometric.slope a.2 a.1*d.2) =
        -jumpD x y u v ε := by
  have h := add_pos_of_nonneg_of_pos hx he
  have k := add_pos_of_nonneg_of_pos hy he
  dsimp only [beforePair,jumpPair]
  rw [show x+ε+(u-x)=u+ε by ring,show y+ε+(v-y)=v+ε by ring,
    jumpD_gap hx hy he.le,gap_eq h k (by positivity) (by positivity),
    psi_eq (add_nonneg hu he.le),psi_eq h.le]
  linarith only [slope_sum h k]

end Details

end Manuscript

#print axioms Manuscript.Details.jumpD_nn
#print axioms Manuscript.Details.jumpD_gap
#print axioms Manuscript.Details.jump_loss

