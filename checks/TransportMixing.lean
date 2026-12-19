import checks.TiltedState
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

theorem bounds_transfer (hε : 0 < ε)
    (hd : IdentDistrib (fun w => (X w,U w)) (fun w => (Y w,V w)) P Q)
    (hh : Bounds P a b c C x ε X U) : Bounds Q a b c C x ε Y V := by
  obtain ⟨he,ht⟩ := tilted_state a ε hd
  obtain ⟨hw,hq,hen,hco⟩ := hh
  rw [he] at hw
  refine ⟨hw,probability_transfer ht hq,?_,?_⟩
  · intro r hr L hL f hf
    have hm : Measurable (fun ν => 1 - exponential a x r f ν) :=
      measurable_const.sub (measurable_exponential a x (hε.trans_le hr.1) hf)
    exact (ht.comp hm).integral_eq.symm.trans_le (hen _ hr _ hL _ hf)
  intro r l hr hl hl' f g hf hg
  have hp := hε.trans_le hr
  have h := covariance_eq ht (measurable_exponential a x hp hf)
    (measurable_exponential a x (hp.trans_le hl) hg)
  exact (congrArg abs h).symm.trans_le (hco _ _ hr hl hl' _ _ hf hg)

end Scales

end Manuscript

#print axioms Manuscript.Scales.bounds_transfer

