import checks.PointGradient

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
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

lemma to_kernel (hd : 1/4 ≤ d) (ht : 0 < t) (x) :
    (Linear.E d (x/√t))^2 ≤ √t/Form.Z * Heat.K t x := by
  have hz := Form.Z_pos
  have hp := sqrt_pos_of_pos ht
  rw [K_scale ht,← mul_assoc,div_mul_div_cancel₀ hz.ne',div_self hp.ne',one_mul,
    Linear.E,weight,← exp_natCast_mul,exp_le_exp]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (x/√t))]

structure Initial (f : ℝ → ℝ) : Prop where
  data : Data f
  cont : Continuous f
  tail : ∃ d ∈ Ioc (1/4:ℝ) (1/2), ∃ D ≥ 0, ∀ x, f x ≤ D * Linear.E d x

lemma Evolution.below_root (U : Evolution a L f u) (S : Setup a L) (hf : Initial f)
    (hT : 0 < T) : ∃ C ≥ 0, ∀ r ≤ T, ∀ x, u r x ≤ C*√(base a L r x) := by
  obtain ⟨d,hd,D,hD,hb⟩ := hf.tail
  obtain ⟨C,hC,he⟩ := S.kernel_below hT
  have hz := Form.Z_pos
  refine ⟨√(D^2 * (√(T+1)/Form.Z*C)),sqrt_nonneg _,fun r hr x => ?_⟩
  have hp := add_pos_of_nonneg_of_pos (le_max_right r (0:ℝ)) zero_lt_one
  have ht : max r 0 + 1 ≤ T + 1 := by gcongr;exact max_le hr hT.le
  have h := pow_le_pow_left₀ (U.nn r x) (U.gaussian hf.data hf.cont hd hD hb r x) 2
  rw [mul_pow] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (to_kernel hd.1.le hp x) (sq_nonneg _))
  have h'' := h'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_div_of_nonneg_right (sqrt_le_sqrt ht) hz.le)
      (he r hr x) (K_pos hp x).le (by positivity)) (sq_nonneg _))
  rw [← Real.sqrt_mul (by positivity)]
  exact (Real.le_sqrt (U.nn r x) (by have := S.positive r x; positivity)).mpr
    (h''.trans_eq (by ring))

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.to_kernel
#print axioms Manuscript.LinearEstimate.Initial
#print axioms Manuscript.LinearEstimate.Evolution.below_root

