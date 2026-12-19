import checks.ScreeningStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales
open StableHeat

theorem total_measurable : Measurable total :=
  SPDE.eval_meas_nn (φ := fun _ => 1) measurable_const (fun _ => zero_le_one)

lemma scaledMass_measurable (a x : ℝ) (j : ℕ) :
    Measurable (fun ν => scaledMass a x ν j) := by
  apply measurable_const.mul
  exact SPDE.eval_meas_nn (φ := fun y => exp (-(y-x)^2 / (64*grid j))) (by fun_prop)
    (fun _ => (exp_pos _).le)

lemma prefixSum_measurable (a L x : ℝ) (k : ℕ) :
    Measurable (fun ν => prefixSum a L x ν k) := by
  apply Finset.measurable_sum
  exact fun i _ => measurable_const.sub
    (measurable_const.mul (scaledMass_measurable a x (i+1))).neg.exp

theorem measurable_screen (a L x η C₀ : ℝ) (J : ℕ) :
    MeasurableSet {ν | screen a L x η C₀ J ν} := by
  simp only [screen,ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le (prefixSum_measurable a L x k) measurable_const

theorem measurable_event (a L x η c₁ c₂ c₃ C₀ : ℝ) (J : ℕ) :
    MeasurableSet (event a L x η c₁ c₂ c₃ C₀ J) := by
  exact (measurableSet_Icc.preimage
    (show Measurable (fun z : State × ℝ => grid J ^ (-gamma a)*z.2) from
      measurable_const.mul measurable_snd)).inter
    ((measurableSet_le (total_measurable.comp measurable_fst) measurable_const).inter
      ((measurable_screen a L x η C₀ J).preimage measurable_fst))

end Scales

end Manuscript

#print axioms Manuscript.Scales.total_measurable
#print axioms Manuscript.Scales.prefixSum_measurable
#print axioms Manuscript.Scales.measurable_screen
#print axioms Manuscript.Scales.measurable_event

