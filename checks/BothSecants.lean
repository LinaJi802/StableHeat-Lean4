import checks.SecantExpansion

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

lemma signed_diff (a L d : ℝ) (f : ℝ → ℝ) (t x) :
    diff a L d f t x = diff a (min (L+d) L) |d| f t x := by
  rcases le_total d 0 with h|h
  · rw [min_eq_left (add_le_of_nonpos_right h),abs_of_nonpos h,diff,diff,inv_neg,
      add_neg_cancel_right]
    ring
  rw [min_eq_right (le_add_of_nonneg_right h),abs_of_nonneg h]

namespace Input

/-- Termwise convergence, including negative as well as positive increments.
The sum here is defined using only the formal linearized potential. -/
theorem derivative_from_expansion (H : Input a L f) (hL : 0 < L) (ht : 0 < t) (x) :
    HasDerivAt (fun l => Y a l f t x) (duhamelValue (rateAt a L f) t x) L := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul]
  change Tendsto (fun h => diff a L h f t x) _ _
  refine tendsto_iff_seq_tendsto.mpr (fun d hd => ?_)
  have hd' := hd.mono_right nhdsWithin_le_nhds
  have hh : ∀ᶠ i in atTop, 0 < |d i| ∧ |d i| < L := by
    filter_upwards [hd.eventually self_mem_nhdsWithin,hd'.abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < L by simpa))] with i hi hi'
    exact ⟨abs_pos.mpr hi,hi'⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 hh
  have hf i := hk (i+k) (Nat.le_add_left k i)
  have he := hd'.comp (tendsto_add_atTop_nat k)
  have hm : Tendsto (fun i => min (L+d (i+k)) L) atTop (𝓝 L) := by
    simpa only [add_zero,min_self] using!
      (he.const_add L).min (tendsto_const_nhds (x := L))
  have hp : Tendsto (fun i => |d (i+k)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using! he.abs
  refine (tendsto_add_atTop_iff_nat k).mp ?_
  simp only [comp_apply]
  refine (H.duhamel_limit hm hp (fun i => ?_) (fun i => (hf i).1)
    (fun i => ?_) ht x).congr (fun i => (signed_diff a L (d (i+k)) f t x).symm)
  · exact le_min (by linarith [(abs_lt.mp (hf i).2).1]) hL.le
  · linarith [(hf i).2,min_le_right (L + d (i+k)) L]

end Input

end StableHeat.Mix

#print axioms StableHeat.Mix.signed_diff
#print axioms StableHeat.Mix.Input.derivative_from_expansion

