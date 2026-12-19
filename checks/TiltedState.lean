import checks.TiltedLaw
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales
open StableHeat

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
  {a x b c C h ε L : ℝ} {X : Ω → State} {Y : Ω' → State} {U : Ω → ℝ} {V : Ω' → ℝ}

lemma measurable_A (a ε : ℝ) : Measurable (A a ε) := by
  unfold A
  fun_prop

lemma measurable_exponential (a x : ℝ) (hh : 0 < h) {f : ℝ → ℝ} (hf : test b L f) :
    Measurable (exponential a x h f) := by
  apply SPDE.transform_meas (φ := fun y => h^(-power a)*f ((y-x)/√h))
  · exact measurable_const.mul (hf.1.measurable.comp
      ((measurable_id'.sub measurable_const).div_const _))
  · exact fun _ => mul_nonneg (Real.rpow_nonneg hh.le _) (hf.2 _).1

lemma tilted_state (a ε : ℝ)
    (hd : IdentDistrib (fun w => (X w,U w)) (fun w => (Y w,V w)) P Q) :
    (∫ t, A a ε (U t) ∂P) = (∫ t, A a ε (V t) ∂Q) ∧
    IdentDistrib X Y (star P a ε U) (star Q a ε V) := by
  have hm : Measurable (fun z : State × ℝ => A a ε z.2) :=
    (measurable_A a ε).comp measurable_snd
  have he : (∫ t, A a ε (U t) ∂P) = ∫ t, A a ε (V t) ∂Q := (hd.comp hm).integral_eq
  refine ⟨he,?_⟩
  unfold star
  rw [he]
  exact (change_measure hd (hm.div_const (∫ t, A a ε (V t) ∂Q)).ennreal_ofReal).comp
    measurable_fst

end Scales

end Manuscript

#print axioms Manuscript.Scales.measurable_A
#print axioms Manuscript.Scales.measurable_exponential
#print axioms Manuscript.Scales.tilted_state

