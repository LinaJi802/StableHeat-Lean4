import checks.ExpQuotient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}

variable {Y Z : Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma avg_integrable (hY : Integrable Y P) (hZ : Integrable Z P) (hy : ∀ w, 0 ≤ Y w)
    (hz : ∀ w, 0 ≤ Z w) :
    Integrable (fun w => exp (-(Y w))*Z w) P := by
  refine hZ.mono' (((Real.continuous_exp.comp_aestronglyMeasurable hY.aestronglyMeasurable.neg)).mul hZ.aestronglyMeasurable) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (hz w))]
  exact mul_le_of_le_one_left (hz w) (exp_le_one_iff.mpr (neg_nonpos.mpr (hy w)))

omit [IsProbabilityMeasure P] in
theorem avg_limit (hY : Integrable Y P) (hZ : Integrable Z P) (hy : ∀ w, 0 ≤ Y w)
    (hz : ∀ w, 0 ≤ Z w) :
    Tendsto (fun n => ∫ w, exp (-(Y w))*incrementExp (mesh n) (Z w) ∂P)
      atTop (𝓝 (∫ w, exp (-(Y w))*Z w ∂P)) := by
  have h := avg_integrable hY hZ hy hz
  refine integral_tendsto_of_tendsto_of_monotone (f := fun n w =>
    exp (-(Y w))*incrementExp (mesh n) (Z w)) ?_ h (ae_of_all _ fun w => ?_)
      (ae_of_all _ fun w => ?_)
  · intro n
    have hc : Continuous (incrementExp (mesh n)) := by unfold incrementExp;fun_prop
    refine h.mono' ((Real.continuous_exp.comp_aestronglyMeasurable hY.aestronglyMeasurable.neg).mul
      (hc.comp_aestronglyMeasurable hZ.aestronglyMeasurable)) ?_
    filter_upwards with w
    have he := increment_range (mesh_pos n) (hz w)
    have hn := (mul_nonneg (hz w) (exp_pos _).le).trans he.1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le hn)]
    exact mul_le_mul_of_nonneg_left he.2 (exp_pos _).le
  · exact fun _ _ hn => mul_le_mul_of_nonneg_left (increment_monotone (hz w) hn) (exp_pos _).le
  exact ((increment_limit (hz w)).comp mesh_limit).const_mul _

end Details

end Manuscript

#print axioms Manuscript.Details.avg_integrable
#print axioms Manuscript.Details.avg_limit

