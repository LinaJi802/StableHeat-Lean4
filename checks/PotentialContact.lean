import checks.PotentialDifference

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a b : ℝ}

lemma log_maximum (P : StableHeat.Profile a) (Q : StableHeat.Profile b)
    (hab : a < b) :
    ∃ x, ∀ y, log (Q.W y) - log (P.W y) ≤ log (Q.W x) - log (P.W x) := by
  have hb := sub_pos.mpr Q.range_a.1
  obtain ⟨d,hd,hd'⟩ := exists_between
    (show max ((a-1)/2/(b-1)) (1/4) < 1/2 by
      rw [max_lt_iff,div_lt_iff₀ hb]
      constructor <;> linarith)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hd
  have h₃ : 0 < (b-1)*d - (a-1)/2 := by
    rw [div_lt_iff₀ hb] at h₁
    linarith
  obtain ⟨A,hA⟩ := P.log_lower
  obtain ⟨B,hB⟩ := Q.log_upper h₂ hd'
  apply positive_quadratic_tail_max (A := log b + (b-1)*B - (log a + (a-1)*A)) _ h₃
  · intro t
    rw [Q.logW_eq,P.logW_eq]
    linarith [mul_le_mul_of_nonneg_left (hA t) (sub_pos.mpr P.range_a.1).le,
      mul_le_mul_of_nonneg_left (hB t) hb.le]
  · exact continuous_iff_continuousAt.mpr fun y =>
      ((Q.dlogW y).sub (P.dlogW y)).continuousAt

/-- The positivity computation is used before concluding strict comparison. -/
theorem compare_potentials (P : StableHeat.Profile a) (Q : StableHeat.Profile b)
    (hab : a < b) (y : ℝ) : Q.W y < P.W y := by
  obtain ⟨x,hx⟩ := log_maximum P Q hab
  obtain ⟨h₁,h₂,h₃⟩ := operator_at_max P Q hab x hx
  by_contra! h
  have hm := (sub_nonneg.mpr (log_le_log (P.W_pos y) h)).trans (hx y)
  have hc := (log_le_log_iff (P.W_pos x) (Q.W_pos x)).mp (sub_nonneg.mp hm)
  exact h₁.not_ge (h₂.trans (h₃ hc))

end Details

end Manuscript

#print axioms Manuscript.Details.log_maximum
#print axioms Manuscript.Details.compare_potentials

