import checks.TrialDifference

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a x T b : ℝ} {w u W U : ℝ → ℝ}

theorem trial_strip (P : StableHeat.Profile a) (hx : 0 ≤ x) : P.U x ∈ Icc 0 x := by
  refine ⟨P.U_nonneg hx,?_⟩
  rcases hx.eq_or_lt with he|hp
  · rw [← he,P.U_zero]
  have hd := min_deriv_nonpos hp le_rfl (f := P.F)
    (fun _ hy => P.falling hy.1 hx hy.2) (P.dF x).hasDerivWithinAt
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hd (P.pos _).le)

lemma trial_ten (P : StableHeat.Profile a) (ha : 19/10 < a) :
    P.U 10 ∈ Ico (0:ℝ) 5 :=
  ⟨P.U_nonneg (by norm_num),P.U_ten_lt ha⟩

end Details

end Manuscript

#print axioms Manuscript.Details.trial_strip
#print axioms Manuscript.Details.trial_ten

