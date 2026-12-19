import checks.SpatialEnvelope

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

lemma dilation (ht : 0 < t) (u : SpaceTime) (x) :
    state u t x = √t/Form.Z * (exp (x^2/2) * u t (√t*x)) := by
  have hz := Form.Z_pos
  have hp := sqrt_pos_of_pos ht
  have he := exp_pos (x^2/2)
  rw [state,renorm,Gap.K_gauss ht,weight,neg_div,exp_neg]
  field_simp

lemma envelope_mem (hd : (1/4:ℝ) < d) :
    MemLp (Details.conjugate (Linear.E d)) 2 m := by
  apply (weighted_envelope hd zero_le_one (by unfold Linear.E;fun_prop :
    Measurable (Linear.E d)) ?_).1
  intro x
  rw [abs_of_pos (show 0 < Linear.E d x from exp_pos _),one_mul]
  exact le_rfl

namespace Subheat
variable (U : Subheat 1 u)
include U

lemma major (hw : Width d D u) (ht : 1 ≤ t) (ht' : t ≤ T) (x) :
    |state u t x| ≤ √T/Form.Z * D * Details.conjugate (Linear.E d) x := by
  have hp := zero_lt_one.trans_le ht
  have hn := U.nn t ht (√t*x)
  have he := U.gaussian hw ht (√t*x)
  rw [mul_div_cancel_left₀ _ (sqrt_pos_of_pos hp).ne'] at he
  have hz := Form.Z_pos
  rw [dilation hp,abs_of_nonneg (by positivity),Details.conjugate]
  refine (mul_le_mul (div_le_div_of_nonneg_right (sqrt_le_sqrt ht') hz.le)
    (mul_le_mul_of_nonneg_left he (exp_pos _).le) (by positivity) (by positivity)).trans_eq ?_
  ring

lemma state_mem (hw : Width d D u) (ht : 1 ≤ t) : MemLp (state u t) 2 m := by
  apply ((envelope_mem hw.range.1).const_mul (√t/Form.Z*D)).mono'
    (Gap.renorm_meas (U.data ht).meas _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact U.major hw ht le_rfl x

lemma state_cont (x : ℝ) : ContinuousOn (fun t => state u t x) (Ici 1) := by
  have hc : Continuous (fun t : ℝ => (t,√t*x)) := by fun_prop
  have hh : ContinuousOn (fun t : ℝ => u t (√t*x)) (Ici 1) :=
    U.heat.cont.comp hc.continuousOn (fun _ ht => ⟨ht,mem_univ _⟩)
  apply ((show Continuous (fun t : ℝ => √t/Form.Z) by fun_prop).continuousOn.mul
    (continuousOn_const (c:=exp (x^2/2)) |>.mul hh)).congr
  exact fun t ht => dilation (zero_lt_one.trans_le ht) u x

end Subheat

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.dilation
#print axioms Manuscript.LinearEstimate.envelope_mem
#print axioms Manuscript.LinearEstimate.Subheat.major
#print axioms Manuscript.LinearEstimate.Subheat.state_mem
#print axioms Manuscript.LinearEstimate.Subheat.state_cont

