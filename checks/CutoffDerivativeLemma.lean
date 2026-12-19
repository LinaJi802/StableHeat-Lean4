import StableHeat.SPDE.Smooth
import StableHeat.Form.Extension

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
def screen (n : ℕ) := cutoff ((n:ℝ)+1)

lemma screen_test (n : ℕ) : Test (screen n) := cutoff_test (by positivity)

lemma screen_le (n : ℕ) (x : ℝ) : |screen n x| ≤ 1 := by
  rw [screen,abs_of_nonneg (cutoff_nn _ _)]
  exact cutoff_le _ _

lemma screen_flat (x : ℝ) :
    ∀ᶠ n in atTop, screen n x = 1 ∧ deriv (screen n) x = 0 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |x|)]
    with n hn
  have he : screen n =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |x| < (n:ℝ)+1 by linarith))] with y hy
    exact cutoff_one (by positivity) (le_of_lt hy)
  exact ⟨he.eq_of_nhds,he.deriv.eq_of_nhds.trans (deriv_const _ _)⟩

lemma screen_slope : ∃ B : ℝ, ∀ n : ℕ, ∀ x : ℝ, |deriv (screen n) x| ≤ B := by
  obtain ⟨B,_,hb⟩ := bump_test.smooth.bounded
  refine ⟨B,fun n x => ?_⟩
  let R := (n:ℝ) + 1
  have hR : 1 ≤ R := by unfold R; simp
  have hd : deriv (screen n) x = deriv bump (x/R) * (1/R) :=
    ((bump_test.smooth.diff _).hasDerivAt.comp x ((hasDerivAt_id' x).div_const R)).deriv
  rw [hd,abs_mul,abs_of_pos (by have := zero_lt_one.trans_le hR; positivity : 0 < 1/R)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((div_le_one (zero_lt_one.trans_le hR)).mpr hR)).trans (hb _).2.1

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.screen_test
#print axioms Manuscript.Sobolev.screen_flat
#print axioms Manuscript.Sobolev.screen_slope

