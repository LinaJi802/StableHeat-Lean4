import checks.ErrorVanishes
import checks.WeightedDuality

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
lemma accumulated_add (ha : a ∈ Ioo (1:ℝ) 2) (s t) :
    accumulated a s + (∫ v in s..t, maximumError a v) = accumulated a t :=
  intervalIntegral.integral_add_adjacent_intervals
    ((max_continuous ha).intervalIntegrable 0 s) ((max_continuous ha).intervalIntegrable s t)

lemma accumulated_mono (ha : a ∈ Ioo (1:ℝ) 2) :
    Monotone (accumulated a) := by
  intro s t hst
  rw [← accumulated_add ha s t]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hst (fun x _ => max_nonneg ha x))

theorem first_integral (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B : ℝ, ∀ t ≥ 0, accumulated a t ≤ B + decayRate a*t/2 := by
  obtain ⟨S,hS,he⟩ := half_late ha
  refine ⟨accumulated a S,fun t ht => ?_⟩
  rcases le_total t S with h|h
  · exact (accumulated_mono ha h).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg (decay_pos ha).le ht) (by norm_num)))
  rw [← accumulated_add ha S t]
  apply add_le_add le_rfl
  refine (intervalIntegral.integral_mono_on h
    ((max_continuous ha).intervalIntegrable _ _)
    (intervalIntegrable_const (c:=decayRate a /2)) (fun v hv => he v hv.1)).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  linarith only [mul_nonneg (decay_pos ha).le hS]

lemma energy_of_upper (ha : a ∈ Ioo (1:ℝ) 2) {b : ℝ}
    (h : ∀ t ≥ 0, accumulated a t ≤ B + b*t) :
    ∃ C > 0, ∀ t ≥ 0, ‖state ha t‖ ≤ C * exp ((-decayRate a+b)*t) := by
  refine ⟨(‖state ha 0‖+1)*exp B,by positivity,fun t ht => ?_⟩
  rw [mul_assoc,← exp_add]
  apply (energy_interval ha ht).trans
  rw [sub_zero]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (exp_le_exp.mpr (by unfold accumulated at h; linarith only [h t ht]))
    (exp_pos _).le (by positivity)

theorem half_rate (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ t ≥ 0, ‖state ha t‖ ≤ C * exp (-decayRate a*t/2) := by
  obtain ⟨B,h⟩ := first_integral ha
  obtain ⟨C,hC,he⟩ := energy_of_upper ha (B:=B) (b:=decayRate a/2)
    (fun t ht => by rw [div_mul_eq_mul_div];exact h t ht)
  refine ⟨C,hC,fun t ht => (he t ht).trans_eq ?_⟩
  ring_nf

theorem L1_half_rate (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ t ≥ 0, (∫ x, |deficit a t x|) ≤ C * exp (-decayRate a*t/2) := by
  obtain ⟨B,hB,h⟩ := half_rate ha
  refine ⟨B/Form.Z,div_pos hB Form.Z_pos,fun t ht => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀' Form.Z_pos]
  exact (L1_energy ha t).trans (h t ht)

end Projection

end Manuscript

#print axioms Manuscript.Projection.accumulated_add
#print axioms Manuscript.Projection.accumulated_mono
#print axioms Manuscript.Projection.first_integral
#print axioms Manuscript.Projection.energy_of_upper
#print axioms Manuscript.Projection.half_rate
#print axioms Manuscript.Projection.L1_half_rate

