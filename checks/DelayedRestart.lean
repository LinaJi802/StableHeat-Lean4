import checks.StoppedCell

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}

/-- For every strictly positive delay, split the stopping time according to
    its position in a deterministic grid with mesh equal to the delay. -/
lemma delayed_restart (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (ht : ∀ w ∈ A, (↑(0:ℝ) ≤ τ w ∧ τ w ≠ ⊤)) (hr : 0 < r) :
    ((base a).restrict A).map (fun w => recent ((τ w).untopD 0 + r) (N w)) =
      base a A • (base a).map N := by
  let j := fun w => ⌊(τ w).untopD 0 / r⌋₊
  have hj : Measurable[hτ.measurableSpace] j := by
    let m' := hτ.measurableSpace
    exact ((hτ.measurable.untopD 0).div_const r).nat_floor
  let D (n : ℕ) := A ∩ j ⁻¹' {n}
  have hd (n : ℕ) : MeasurableSet[hτ.measurableSpace] (D n) :=
    hA.inter (hj (measurableSet_singleton _))
  have hm (n) := hτ.measurableSpace_le _ (hd n)
  have hi : Pairwise (onFun Disjoint D) := by
    intro n k hnk
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact hnk ((show j w = n from hw.2).symm.trans hw'.2)
  have hu : A = ⋃ n, D n := by
    ext w
    simp [D]
  have hb (n : ℕ) (w) (hw : w ∈ D n) :
      τ w ≤ ↑(((n:ℝ)+1)*r) ∧ ((n:ℝ)+1)*r ≤ (τ w).untopD 0 + r := by
    have he : j w = n := hw.2
    subst n
    dsimp only [j]
    generalize hx : τ w = x
    have hh := ht w hw.1
    rw [hx] at hh
    induction x with
    | top => exact (hh.2 rfl).elim
    | coe c =>
      simp only [WithTop.untopD_coe,WithTop.coe_le_coe] at *
      constructor
      · exact ((div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (c/r))).le
      · rw [add_mul,one_mul]
        exact add_le_add_left ((le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hh.1 hr.le))) _
  ext B hB
  let F := {w | recent ((τ w).untopD 0 + r) (N w) ∈ B}
  have hX : Measurable (fun w => recent ((τ w).untopD 0 + r) (N w)) :=
    random_recent measurable_id' ((hτ.measurable'.untopD 0).add measurable_const)
  have hF : MeasurableSet F := hX hB
  rw [Measure.map_apply hX hB,Measure.restrict_apply (hX hB),inter_comm,_root_.smul_apply,smul_eq_mul]
  change base a (A ∩ F) = base a A * (base a).map N B
  have hf : Pairwise (onFun Disjoint fun n => D n ∩ F) :=
    fun i j h => (hi h).mono inter_subset_left inter_subset_left
  rw [hu,iUnion_inter,measure_iUnion hf (fun n => (hm n).inter hF),
    measure_iUnion hi hm,← ENNReal.tsum_mul_right]
  exact tsum_congr fun n => stopped_cell hτ (hd n) (t := ((n:ℝ)+1)*r)
    (by positivity) (fun w hw => (hb n w hw).1) (fun w hw => (hb n w hw).2) hB

end Details

end Manuscript

#print axioms Manuscript.Details.delayed_restart

