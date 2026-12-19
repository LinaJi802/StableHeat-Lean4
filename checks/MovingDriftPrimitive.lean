import checks.MovingJointContinuity
import checks.StandardMeasures

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

variable {q : ℝ → SPDE.State}

open scoped StableHeat.Restart.Space in
lemma regular_path_int (h : SPDE.Regular T d) (hT : 0 ≤ T) (hq : SPDE.Cad q) :
    IntegrableOn (fun r => SPDE.eval (q r) (d r)) (Icc 0 T) := by
  have hm : Measurable (uncurry (movingValue T d)) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro ν
      exact (h.eval_cont ν).comp_continuous (trim_cont T) (trim_mem hT)
    exact fun t => eval_meas (h.bb (trim_mem hT t))
  have hm' : Measurable (fun r => movingValue T d r (q (max r 0))) :=
    hm.comp (measurable_id.prodMk hq.isRightContinuous.measurable)
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨C,_,hc⟩ := hq.mass (T := T)
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (hm'.aestronglyMeasurable.congr ?_) (A*C) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simp only [movingValue,trim_eq hr,max_eq_left hr.1]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_eq_abs]
  exact (bound_eval (q r) (ha _ hr)).trans (mul_le_mul_of_nonneg_left (hc _ hr) hA)

def driftPrimitive (q : ℝ → SPDE.State) (T : ℝ) (d : SPDE.Surface) (t : ℝ) :=
  ∫ r in Ioc 0 (trimTime T t), SPDE.eval (q r) (d r)

lemma drift_cont (h : SPDE.Regular T d) (hT : 0 ≤ T) (hq : SPDE.Cad q) :
    Continuous (driftPrimitive q T d) :=
  (intervalIntegral.continuousOn_primitive (regular_path_int h hT hq)).comp_continuous
    (trim_cont T) (trim_mem hT)

end Details

end Manuscript

#print axioms Manuscript.Details.regular_path_int
#print axioms Manuscript.Details.drift_cont

