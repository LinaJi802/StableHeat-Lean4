import checks.Contract
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a z : ℝ}

/-- Line 245. The right-hand limit of the derivative is infinite. -/
theorem root_slope (ha : 1 < a) :
    Tendsto (deriv (fun u : ℝ => u ^ (1/a))) (𝓝[>] 0) atTop := by
  have hp := zero_lt_one.trans ha
  have he : 1/a - 1 < 0 := sub_neg.mpr ((div_lt_one hp).mpr ha)
  rw [Real.deriv_rpow_const']
  exact (tendsto_rpow_neg_nhdsGT_zero he).const_mul_atTop (one_div_pos.mpr hp)

/-- For the same fixed mark, comparison with zero loses every Lipschitz bound. -/
theorem mark_amplifies (ha : 1 < a) (hz : 0 < z) (C : ℝ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), C*u < z*u^(1/a) - z*(0:ℝ)^(1/a) := by
  have hp := zero_lt_one.trans ha
  have he : 1/a - 1 < 0 := sub_neg.mpr ((div_lt_one hp).mpr ha)
  have ht := (tendsto_rpow_neg_nhdsGT_zero he).const_mul_atTop hz
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_gt_atTop C)] with u hu hh
  have hx : 0 < u := hu
  have hq := mul_lt_mul_of_pos_right (show C < z * u ^ (1/a - 1) from hh) hx
  rw [Real.rpow_sub_one hx.ne',mul_assoc,div_mul_cancel₀ _ hx.ne'] at hq
  rwa [Real.zero_rpow (one_div_pos.mpr hp).ne',mul_zero,sub_zero]

end Details

end Manuscript

#print axioms Manuscript.Details.root_slope
#print axioms Manuscript.Details.mark_amplifies

