import checks.TruncatedShift

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Levy Cut Poisson
variable {a d v u x y z r t b s T R C : ℝ} {f g : ℝ → ℝ}

lemma kernel_square_limit (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    (∫⁻ r, ENNReal.ofReal (r^2 * kernelGap a d r) ∂positives) =
      ENNReal.ofReal (2*mixed a d - Cut.err a d) := by
  let f := fun n r => ENNReal.ofReal (cappedSquare (capRadius n) r * kernelGap a d r)
  have hm (n) : Measurable (f n) :=
    ((show Measurable (cappedSquare (capRadius n)) by unfold cappedSquare; fun_prop).mul
      (gapWeight_meas _ _)).ennreal_ofReal
  have hz : ∀ᵐ r ∂positives, 0 < r := ae_restrict_mem measurableSet_Ioi
  have hi : ∀ᵐ r ∂positives, Monotone (fun n => f n r) := by
    filter_upwards [hz] with r hr n m hnm
    have hn : capRadius n ≤ capRadius m := add_le_add_left (by exact_mod_cast hnm) _
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_min hr.le (capRadius_pos n).le) (min_le_min_left _ hn) 2)
      (gapWeight_nn ha hd.le hr))
  have ht : ∀ᵐ r ∂positives, Tendsto (fun n => f n r) atTop
      (𝓝 (ENNReal.ofReal (r^2 * kernelGap a d r))) := by
    filter_upwards with r
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [capRadius_large r] with n hn
    simp [f,cappedSquare,min_eq_left hn]
  refine tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hm n).aemeasurable) hi ht) ((ENNReal.tendsto_ofReal (capped_limit ha hd)).congr' ?_)
  filter_upwards with n
  obtain ⟨hu,he⟩ := capped_difference ha hd (capRadius_pos n)
  rw [← he]
  exact ofReal_integral_eq_lintegral_ofReal hu (hz.mono fun _ hr =>
    mul_nonneg (sq_nonneg _) (gapWeight_nn ha hd.le hr))

theorem kernel_square_mass (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    Integrable (fun r => r^2 * kernelGap a d r) positives ∧
    (∫ r, r^2 * kernelGap a d r ∂positives) = 2*mixed a d - Cut.err a d := by
  have hn : 0 ≤ᵐ[positives] (fun r => r^2 * kernelGap a d r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (sq_nonneg _) (gapWeight_nn ha hd.le hr)
  have hp : 0 ≤ 2*mixed a d - Cut.err a d := by
    rw [← (squareLoss_mean ha hd).2]
    exact integral_nonneg_of_ae ((Levy.ae_pos a).mono fun z hz =>
      sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) (shifted_le hd.le hz.le) 2))
  have he := kernel_square_limit ha hd
  have hb := Budget.of_cap
    ((measurable_id'.pow_const (2:ℕ)).mul (gapWeight_meas _ _)) hn hp he.le
  refine ⟨hb.int,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hb.int.aestronglyMeasurable,
    he,ENNReal.toReal_ofReal hp]

end Details

end Manuscript

#print axioms Manuscript.Details.kernel_square_limit
#print axioms Manuscript.Details.kernel_square_mass

