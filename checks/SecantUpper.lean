import checks.JointGradient
import checks.SeriesDerivative

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
variable (H : Input a L f)
include H

lemma Input.secant_left (hd : 0 < d) (hl : d ≤ L) (ht : 0 < t) (x) :
    B a L f t x ≤ diff a (L-d) d f t x := by
  apply le_of_tendsto (H.diff_tendsto ht x)
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact H.ordered_secants (sub_le_self _ hd.le)
    (by rw [sub_add_cancel]; exact le_add_of_nonneg_right (show 0 < h from hh).le)
    (sub_nonneg.mpr hl) hh hd ht x

lemma Input.secant_right (hd : 0 < d) (ht : 0 < t) (x) :
    diff a L d f t x ≤ B a L f t x := by
  apply ge_of_tendsto (H.diff_tendsto ht x)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with h hh h'
  exact H.ordered_secants le_rfl (add_le_add_right (show h < d from h').le L) H.hL hd hh ht _

lemma Input.derivative_le (hL : 0 < L) (ht : 0 < t) (x) : L * B a L f t x ≤ Y a L f t x := by
  have he := H.secant_left hL le_rfl ht x
  rw [diff,sub_self,zero_add] at he
  have h₀ : Input a 0 f := ⟨H.ha,le_rfl,H.hf⟩
  exact ((le_inv_mul_iff₀ hL).mp he).trans (sub_le_self _ (h₀.nn ht x))

lemma Input.left_limit (hL : 0 < L) (ht : 0 < t) (x) :
    Tendsto (fun h => diff a (L-h) h f t x) (𝓝[>] (0:ℝ)) (𝓝 (B a L f t x)) := by
  have he := H.differentiate_by_series hL ht x
  rw [hasDerivAt_iff_tendsto_slope_zero] at he
  simp only [smul_eq_mul] at he
  have hn : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (show Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 (-(0:ℝ))) from
        (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds),
      by filter_upwards [self_mem_nhdsWithin] with y hy
         exact neg_ne_zero.mpr (show 0 < y from hy).ne'⟩
  refine (he.comp hn).congr' (Eventually.of_forall fun d => ?_)
  simp only [Function.comp_apply,diff,sub_add_cancel,← sub_eq_add_neg,inv_neg]
  ring

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.secant_left
#print axioms StableHeat.Mix.Input.derivative_le
#print axioms StableHeat.Mix.Input.left_limit

