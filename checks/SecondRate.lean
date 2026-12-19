import checks.FirstSmoothing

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
theorem integrable_error (ha : a ∈ Ioo (1:ℝ) 2) :
    IntegrableOn (maximumError a) (Ioi 0) := by
  obtain ⟨B,_,hB⟩ := all_error ha
  have hb := integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos (error_pos ha))) 0
  apply (hb.const_mul B).mono' (max_continuous ha).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (max_nonneg ha t)]
  exact hB t (le_of_lt ht)

theorem second_integral (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B : ℝ, ∀ t ≥ 0, accumulated a t ≤ B := by
  refine ⟨∫ v in Ioi (0:ℝ), maximumError a v,fun t ht => ?_⟩
  rw [accumulated,intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set (integrable_error ha) (ae_of_all _ (max_nonneg ha))
    (Eventually.of_forall fun _ h => h.1)

theorem full_rate (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ t ≥ 0, ‖state ha t‖ ≤ C * exp (-decayRate a*t) := by
  obtain ⟨B,hB⟩ := second_integral ha
  simpa only [add_zero] using energy_of_upper ha (B:=B) (b:=0)
    (fun t ht => by simpa only [zero_mul,add_zero] using hB t ht)

theorem two_rates (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∃ B > 0, ∀ t ≥ 0,
      √(squareNorm a t) ≤ C*exp (-decayRate a*t+∫ v in Ioc 0 t, maximumError a v) ∧
      C*exp (-decayRate a*t+∫ v in Ioc 0 t, maximumError a v) ≤ B*exp (-decayRate a*t/2) ∧
      √(squareNorm a t) ≤ B*exp (-decayRate a*t) := by
  obtain ⟨R,h⟩ := first_integral ha
  obtain ⟨B,hB,hf⟩ := full_rate ha
  let C := ‖state ha 0‖+1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,max (C*exp R) B,hB.trans_le (le_max_right _ _),fun t ht => ?_⟩
  rw [norm_agrees ha]
  refine ⟨(energy_from_zero ha ht).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le),?_,
    (hf t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)⟩
  have he := h t ht
  rw [accumulated,intervalIntegral.integral_of_le ht] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (C*exp R) B) (exp_pos _).le)
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [he])) hC.le

end Projection

end Manuscript

#print axioms Manuscript.Projection.integrable_error
#print axioms Manuscript.Projection.second_integral
#print axioms Manuscript.Projection.full_rate
#print axioms Manuscript.Projection.two_rates

