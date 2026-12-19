import checks.TerminalUpper
import checks.EndpointsByProjection

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}

theorem Model.terminal_lower (M : Model a) (hμ : μ ≠ 0) :
    ∃ c > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ T ≥ 1, ∀ x, |x| ≤ 1 → c ≤ terminal μ a ε T x zero := by
  obtain ⟨R,hR,h⟩ := mass_compact hμ
  obtain ⟨c,hc,_,_,hb⟩ := M.endpoints_by_projection (R+1)
  refine ⟨(μ : Measure ℝ).real (Icc (-R) R) * (exp (-((R+1)^2)/2)*c),by positivity,?_⟩
  intro ε he T ht x hx
  have hp := zero_lt_one.trans_le ht
  rw [terminal_integral hp]
  refine obs_floor μ x (term_data M.ha he.1 hp data_zero) fun y hy => ?_
  have hz : |(y-x)/√T| ≤ R+1 := by
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    refine (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr ht)).trans ?_
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr hy) hx)
  rw [terminal_identity hp]
  exact mul_le_mul (exp_le_exp.mpr (by
    have hh := sq_le_sq.mpr (hz.trans (le_abs_self _))
    linarith)) (hb ε he.1 T (he.2.trans ht) _ hz).1 hc.le (exp_pos _).le

end StableHeat.Mix

#print axioms StableHeat.Mix.Model.terminal_lower

