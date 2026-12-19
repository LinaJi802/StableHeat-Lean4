import checks.DominatedPieces

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T v x y : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {F : Poisson.Field Ω} {H : SPDE.Density Ω}

theorem highMark_budget (ha : a ∈ Ioo (1:ℝ) 2) (hh : Predictable ℱ H)
    (hi : inputPower P a T H < ∞) (hf : Known ℱ F) (hb : Controlled P a T F H) (hv : 0 < v) :
    Budget (P.prod (intensity a))
      (fun q => |segmentField (highMark H F v) 0 T q.1 q.2|)
      (4 * v^((1:ℝ)-a) * (inputPower P a T H).toReal) := by
  have h := (linear_cost ha hh hi (inv_pos.mpr hv).le).scale
    (by positivity : 0 ≤ 4*v)
  rw [rpow_sub hv,rpow_one,div_eq_mul_inv,← inv_rpow hv.le]
  have hm := ((split_known hh hf v).2.segment 0 T).meas
  refine (h.mono (continuous_abs.measurable.comp hm)
    (ae_of_all _ fun _ => abs_nonneg _) ?_).bigger (by ring_nf; exact le_rfl)
  filter_upwards [hb] with q hq
  simp only [comp_apply,uncurry,segmentField,highMark]
  by_cases ht : q.2.1 ∈ Ioc 0 T
  · simp only [ite_eq_left ht]
    split
    · rw [abs_zero]
      exact mul_nonneg (by positivity) (toll_nn _)
    exact upper_scale hv (hq ht) (lt_of_not_ge (by assumption))
  simp only [ite_eq_right ht,abs_zero]
  exact mul_nonneg (by positivity) (toll_nn _)

end Details

end Manuscript

#print axioms Manuscript.Details.highMark_budget

