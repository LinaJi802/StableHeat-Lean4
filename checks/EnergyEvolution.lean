import checks.SpectralDissipation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
lemma square_decay {X Y R S : ℝ} (hY : 0 ≤ Y)
    (h : X^2 * exp (2*R) ≤ Y^2 * exp (2*S)) :
    X ≤ Y * exp (S-R) := by
  have h' : X^2 ≤ (Y * exp (S-R))^2 := by
    apply le_of_mul_le_mul_right _ (exp_pos (2*R))
    refine h.trans_eq ?_
    rw [mul_pow,sq (exp _),← exp_add,mul_assoc,← exp_add]
    ring_nf
  nlinarith [mul_nonneg hY (exp_pos (S-R)).le]

theorem energy_interval (ha : a ∈ Ioo (1:ℝ) 2) (hst : s ≤ t) :
    ‖state ha t‖ ≤ ‖state ha s‖ *
      exp (-decayRate a*(t-s) + ∫ v in s..t, maximumError a v) := by
  have h := square_decay (norm_nonneg _) (weighted_norm_antitone ha hst)
  have hc := max_continuous ha
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable s t)
  refine h.trans_eq ?_
  unfold accumulated
  rw [← e]
  ring_nf

theorem energy_from_zero (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t) :
    ‖state ha t‖ ≤ ‖state ha 0‖ *
      exp (-decayRate a*t + ∫ v in Ioc 0 t, maximumError a v) := by
  simpa only [sub_zero,intervalIntegral.integral_of_le ht] using energy_interval ha ht

lemma norm_agrees (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    √(squareNorm a t) = ‖state ha t‖ := by
  have he : ‖state ha t‖ ^ 2 = squareNorm a t := norm_ae (state_ae ha t)
  rw [← he,sqrt_sq (norm_nonneg _)]

end Projection

end Manuscript

#print axioms Manuscript.Projection.square_decay
#print axioms Manuscript.Projection.energy_interval
#print axioms Manuscript.Projection.energy_from_zero
#print axioms Manuscript.Projection.norm_agrees

