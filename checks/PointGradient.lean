import checks.PositiveGradient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

namespace Setup
variable (S : Setup a L)
include S

lemma lap_bound (hT : 0 < T) :
    ∃ B ≥ 0, ∀ r ≤ T, ∀ x, |deriv (deriv (base a L r)) x| ≤ B := by
  obtain ⟨g,hg⟩ := S.input.Y_start (show 0 < (1/2:ℝ) by norm_num)
  rw [Mix.Y_zero] at hg
  obtain ⟨B,hB,hb⟩ := hg.lap_bound S.ha (show 0 < (1/2:ℝ) by norm_num)
    (show 1/2 ≤ T+1/2 by linarith)
  refine ⟨B,hB,fun r hr x => ?_⟩
  have he := le_max_right r (0:ℝ)
  have hl := max_le hr hT.le
  rw [base,resetTime,restart_mild S.ha (Free.of_point S.hL.le)
    (point_mild S.ha S.hL.le) (s:=1/2) (by norm_num) (by linarith)]
  exact hb _ ⟨by linarith,by linarith⟩ x

lemma deriv_bound (hT : 0 < T) :
    ∃ B ≥ 0, ∀ r ≤ T, ∀ x, |deriv (base a L r) x| ≤ B * √(base a L r x) := by
  obtain ⟨B,hB,hb⟩ := S.lap_bound hT
  have hp := mild_classical S.ha (Free.of_point S.hL.le) (point_mild S.ha S.hL.le)
  refine ⟨1+B,by positivity,fun r hr => ?_⟩
  have hh := add_pos_of_nonneg_of_pos (le_max_right r (0:ℝ)) zero_lt_one
  exact first_by_value (hp.dx _ hh) (hp.dxx _ hh) hB (hb r hr) (S.positive r)

lemma kernel_below (hT : 0 < T) :
    ∃ C > 0, ∀ r ≤ T, ∀ x, Heat.K (max r 0+1) x ≤ C * base a L r x := by
  obtain ⟨c,hc⟩ := exists_cap S.ha (Free.of_point S.hL.le)
  have hl := S.hL
  refine ⟨Heat.E c (T+1)/L,div_pos (E_pos _ _) hl,fun r hr x => ?_⟩
  have hp := add_pos_of_nonneg_of_pos (le_max_right r (0:ℝ)) zero_lt_one
  have ht : max r 0 + 1 ≤ T + 1 := by gcongr;exact max_le hr hT.le
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm]
  exact (hc.lower (point_mild S.ha hl.le) hp x).trans
    (mul_le_mul_of_nonneg_right (E_mono hc.pos ht) (S.positive r x).le)

end Setup

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Setup.lap_bound
#print axioms Manuscript.LinearEstimate.Setup.deriv_bound
#print axioms Manuscript.LinearEstimate.Setup.kernel_below

