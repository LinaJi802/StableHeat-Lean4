import checks.QuadraticShift

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

def capRadius (n : ℕ) : ℝ := (n:ℝ) + 1
lemma capRadius_pos (n : ℕ) : 0 < capRadius n := by unfold capRadius; positivity
lemma capRadius_large (z : ℝ) : ∀ᶠ n : ℕ in atTop, z ≤ capRadius n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z)] with n hn
  exact hn.trans (le_add_of_nonneg_right zero_le_one)

lemma capped_difference (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hR : 0 < R) :
    Integrable (fun r => cappedSquare R r * kernelGap a d r) positives ∧
    (∫ r, cappedSquare R r * kernelGap a d r ∂positives) =
      ∫ z, cappedLoss d R z ∂nu a := by
  have hi := capped_int ha hR
  have hm : Measurable (cappedSquare R) := by unfold cappedSquare; fun_prop
  refine shift_difference ha hd.le hm (by simp [cappedSquare,hR.le]) (fun _ => sq_nonneg _) hi ?_
  refine hi.mono' (hm.comp (by unfold shifted; fun_prop)).aestronglyMeasurable ?_
  filter_upwards [Levy.ae_pos a] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cappedSquare R (shifted d z) from sq_nonneg _)]
  exact capped_mono hR.le (le_max_right _ _) (shifted_le hd.le hz.le)

theorem capped_limit (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    Tendsto (fun n => ∫ z, cappedLoss d (capRadius n) z ∂nu a)
      atTop (𝓝 (2*mixed a d - Cut.err a d)) := by
  obtain ⟨hi,he⟩ := squareLoss_mean ha hd
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (squareLoss d) _ hi
  · intro n
    filter_upwards [Levy.ae_pos a] with z hz
    have h := capped_comparison hd.le (capRadius_pos n).le hz.le
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  · filter_upwards [Levy.ae_pos a] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [capRadius_large z] with n hn
    simp only [cappedLoss,squareLoss,cappedSquare,min_eq_left hn,
      min_eq_left ((shifted_le hd.le hz.le).trans hn)]
  · intro n
    exact (show Measurable _ from by unfold cappedLoss cappedSquare shifted; fun_prop).aestronglyMeasurable

end Details

end Manuscript

#print axioms Manuscript.Details.capRadius_pos
#print axioms Manuscript.Details.capRadius_large
#print axioms Manuscript.Details.capped_difference
#print axioms Manuscript.Details.capped_limit

