import checks.PeakSplit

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
variable [IsProbabilityMeasure P] {I J K : ℝ → Ω → ℝ}

theorem low_probability (hJ : IntegralOn N₀ (lowMark H F v) T J) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hh : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) (hv : 0 < v) :
    P.real {w | v/2 < peak J T w} ≤ 64*v^(-a)*(inputPower P a T H).toReal := by
  have c := low_peak hJ ha hT hh hi hf hb hv
  apply le_of_mul_le_mul_left _ (show 0 < (v/2)^2 by positivity)
  have he : {w | v/2 < peak J T w} ⊆ {w | (v/2)^2 ≤ peak J T w ^ 2} :=
    fun _ hw => pow_le_pow_left₀ (half_pos hv).le (le_of_lt hw) 2
  refine (mul_le_mul_of_nonneg_left (measureReal_mono he) (sq_nonneg (v/2))).trans
    ((mul_meas_ge_le_integral_of_nonneg c.nn c.int _).trans (c.le.trans_eq ?_))
  rw [sub_eq_add_neg, rpow_add hv, rpow_two]
  ring

theorem high_probability (hK : IntegralOn N₀ (highMark H F v) T K) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hh : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) (hv : 0 < v) :
    P.real {w | v/2 < peak K T w} ≤ 32*v^(-a)*(inputPower P a T H).toReal := by
  have hm := (split_known hh hf v).2
  apply hK.maximal hT (finite_cost ha hh hi hm (split_control hb v).2) (half_pos hv)
  have b := (highMark_budget ha hh hi hf hb hv).scale (show 0 ≤ 4 / (v/2) by positivity)
  have hg := toll_cont.measurable.comp
    ((measurable_const (a := 4 / (v/2))).mul (hm.segment 0 T).meas)
  refine (b.mono hg (ae_of_all _ fun _ => toll_nn _) ?_).bigger ?_
  · exact ae_of_all _ fun q => (toll_le _).trans_eq (by
      simp only [abs_mul,abs_of_pos (by positivity : 0 < 4 / (v/2)),uncurry,Pi.mul_apply])
  rw [sub_eq_add_neg, rpow_add hv, rpow_one]
  field_simp
  ring_nf
  exact le_rfl

end Details

end Manuscript

#print axioms Manuscript.Details.low_probability
#print axioms Manuscript.Details.high_probability

