import checks.IntervalRecurrence

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cert
variable {a w x : ℝ} {A W : ℤ} {b : Bool} {n k : ℕ} {Y D Z : Cert.Box}

def stepSeries (A : ℤ) (k : ℕ) (Y : Cert.Box) (n : ℕ) :=
  lookup (coeffs A (pointX k) Y n)

def stepRemainder (A : ℤ) (k : ℕ) (D : Cert.Box) (n : ℕ) :=
  lookup (coeffs A (Cert.slab k) D (n+1)) (n+1)

def TaylorStage (P : Curve a w) (A : ℤ) (k : ℕ) (Y D : Cert.Box) (n : ℕ) :=
  (∀ j ≤ n, (stepSeries A k Y n j).Holds (P.coeff (timeAt k) j)) ∧
  (∀ z ∈ Icc (timeAt k) (timeAt (k+1)),
    (stepRemainder A k D n).Holds (P.coeff z (n+1))) ∧
  (∀ i : Coord, ∃ z ∈ Icc (timeAt k) (timeAt (k+1)), P.y (timeAt (k+1)) i =
    (∑ j ∈ Finset.range (n+1), P.coeff (timeAt k) j i) + P.coeff z (n+1) i) ∧
  (nextBox A k Y D n).Holds (P.y (timeAt (k+1)))

lemma next_expansion (A : ℤ) (k : ℕ) (Y D : Cert.Box) (i : Coord) :
    (nextBox A k Y D).get i =
      (I.sum (fun j => (stepSeries A k Y 33 j).get i) 34).add
        ((stepRemainder A k D 33).get i) := by
  rw [nextBox,Box.get_zip,Box.get_collect]
  rfl

theorem taylor_stage (P : Curve a w) (ha : Represents A a)
    (ht : Icc (timeAt k) (timeAt (k+1)) ⊆ window) (hy : Y.Holds (P.y (timeAt k)))
    (hd : ∀ t ∈ Icc (timeAt k) (timeAt (k+1)), D.Holds (P.y t)) (hc : D.cap = true)
    (n : ℕ) : TaylorStage P A k Y D n := by
  have hx : timeAt k ∈ Icc (timeAt k) (timeAt (k+1)) :=
    ⟨le_rfl,by rw [time_succ]; exact le_add_of_nonneg_right step_pos.le⟩
  refine ⟨(all_coefficients P ha (point_holds k) (ht hx) ((hd _ hx).norm_lt hc) hy n).2,
    ?_,?_,P.nextBox_holds ha n ht hy hd hc⟩
  · intro z hz
    exact (all_coefficients P ha (slab_holds hz) (ht hz) ((hd z hz).norm_lt hc) (hd z hz)
      (n+1)).2 (n+1) le_rfl
  · intro i
    rw [time_succ]
    exact P.taylor (by rwa [← time_succ]) n i

end Details

end Manuscript

#print axioms Manuscript.Details.next_expansion
#print axioms Manuscript.Details.taylor_stage

