import checks.MarkPrices

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

theorem mark_by_calculus (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A)
    (hj : 0 ≤ j) (D : ℝ) (he : e = orientation z * |e|) (hz : z = 0 → e = 0) :
    Budget (nu a) (q.localRem D A e j)
      (128*(|e|^a*q.multiplier a D A z) + 64*(j^a*q.error a A)) := by
  have hp := q.slope_pos hA.le
  have h₁ := horizontal_price q ha hA hz D
  have h₂ := vertical_price q ha hA hj D
  have h₃ := (cost_budget ha (q.den hA.le) hj).scale hp.le
  have h := ((h₁.add h₂).scale (by norm_num : (0:ℝ) ≤ 1/2)).add h₃
  refine (h.bigger ?_).mono ?_ ?_ ?_
  · unfold Tune.error
    have ht := mul_nonneg (mul_nonneg (rpow_nonneg hj a) hp.le)
      (rpow_nonneg (q.den hA.le).le (1-a))
    linarith only [ht]
  · unfold Tune.localRem Tune.rem Tune.grad Tune.φ N nx ny Tune.σ Tune.slope
    fun_prop
  · filter_upwards [Levy.ae_pos a] with l hl
    exact q.rem_nn _ _ hA.le (add_nonneg hA.le (mul_nonneg hj hl.le))
  filter_upwards [Levy.ae_pos a] with l hl
  exact resolve_mark q hA hj hl.le D he

end Details

end Manuscript

#print axioms Manuscript.Details.mark_by_calculus

