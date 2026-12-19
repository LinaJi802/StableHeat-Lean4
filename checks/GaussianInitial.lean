import checks.SpectrumByEnergy
import checks.LinearProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
def tailFactor (d : ℝ) := √(Form.Z * ∫ x : ℝ, exp (-(2*d-1/2)*x^2))

lemma weighted_envelope (hd : 1/4 < d) (hD : 0 ≤ D)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ D * exp (-d*x^2)) :
    MemLp (Details.conjugate f) 2 m ∧
      √(normSq (Details.conjugate f)) ≤ tailFactor d * D := by
  have h (x) : weight x * (Details.conjugate f x)^2 ≤ D^2 * exp (-(2*d-1/2)*x^2) := by
    unfold Details.conjugate
    rw [mul_pow,← mul_assoc]
    have h' := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    rw [sq_abs] at h'
    apply (mul_le_mul_of_nonneg_left h'
      (mul_nonneg (weight_pos _).le (sq_nonneg _))).trans_eq
    rw [weight,mul_pow,← exp_natCast_mul,← exp_natCast_mul,← exp_add,
      mul_left_comm,← exp_add]
    ring_nf
  have hm : Measurable (Details.conjugate f) := by unfold Details.conjugate;fun_prop
  have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
  have hi := (integrable_exp_neg_mul_sq (b:=2*d-1/2) (by linarith)).const_mul (D^2)
  have hj : Integrable (fun x => weight x * (Details.conjugate f x)^2) := by
    apply hi.mono' (hw.measurable.mul (hm.pow_const (2:ℕ))).aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos _).le (sq_nonneg _))]
    exact h x
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (gaussian_integrable.mpr hj),?_⟩
  have hv := integral_mono hj hi h
  rw [integral_const_mul] at hv
  rw [normSq,gaussian_integral]
  refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv Form.Z_pos.le)).trans_eq ?_
  rw [mul_left_comm,Real.sqrt_mul (sq_nonneg _),sqrt_sq hD,mul_comm]
  rfl

lemma width (hc : c ∈ Ioo (0:ℝ) 4) : 1/4 < 1/c :=
  one_div_lt_one_div_of_lt hc.1 hc.2

theorem initial_L2 (hc : c ∈ Ioo (0:ℝ) 4) (hD : 0 ≤ D)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ D * exp (-(x^2)/c)) :
    MemLp (Details.conjugate f) 2 m ∧
      √(normSq (Details.conjugate f)) ≤ tailFactor (1/c) * D :=
  weighted_envelope (width hc) hD hf (fun x => by
    rw [show -(1/c)*x^2 = -(x^2)/c by ring]
    exact hb x)

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.tailFactor
#print axioms Manuscript.LinearEstimate.weighted_envelope
#print axioms Manuscript.LinearEstimate.width
#print axioms Manuscript.LinearEstimate.initial_L2

