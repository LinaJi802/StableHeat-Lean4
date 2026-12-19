import checks.BothSecants

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

namespace Input
variable (H : Input a L f)
include H

theorem sum_is_B (hL : 0 < L) (ht : 0 < t) (x) :
    duhamelValue (rateAt a L f) t x = B a L f t x := by
  have he := H.derivative_from_expansion hL ht x
  rw [hasDerivAt_iff_tendsto_slope_zero] at he
  simp only [smul_eq_mul] at he
  change Tendsto (fun h => diff a L h f t x) _ _ at he
  exact tendsto_nhds_unique (he.mono_left (nhdsGT_le_nhdsNE _)) (H.diff_tendsto ht x)

theorem differentiate_by_series (hL : 0 < L) (ht : 0 < t) (x) :
    HasDerivAt (fun l => Y a l f t x) (B a L f t x) L :=
  (H.derivative_from_expansion hL ht x).congr_deriv (H.sum_is_B hL ht x)

theorem series_estimates (hL : 0 < L) (hc : ∀ z, |f z| ≤ C) (ht : 0 < t) (x) :
    let q := pointPrice a L C
    let u := fun n => insertion (rateAt a L f) K n t x
    Rate q ∧ HasSum u (B a L f t x) ∧ Summable (fun n => ‖u n‖) ∧
      (∑' n, |u n|) ≤ exp (∫ s in 0..t, q s) * K t x ∧
      ∀ (l d : ℝ), 0 ≤ l → 0 < d → l+d ≤ 2*L →
      let w := fun n => insertion (θrate a l d f) K n t x
      (∀ s > 0, ∀ y, |θrate a l d f s y| ≤ priceConstant a *
        (L^(a-1) * s^((1-a)/2) + C^(a-1))) ∧ HasSum w (diff a l d f t x) ∧
        Summable (fun n => ‖w n‖) ∧
        (∑' n, |w n|) ≤ exp (∫ s in 0..t, q s) * K t x := by
  have hb := point_budget H.ha H.hL ((abs_nonneg _).trans (hc 0))
  have hv := H.limit_cost (show L ≤ 2 * L by linarith) hc
  have hs := hv.absolute hb kernel_within ht x
  refine ⟨hb.rate,?_,hs.1,hs.2,fun l d hl hd he => ?_⟩
  · rw [← H.sum_is_B hL ht x]
    exact hs.1.of_norm.hasSum
  have H' : Input a l f := ⟨H.ha,hl,H.hf⟩
  exact ⟨fun s h y => ((H'.secant_cost hd he hc).bound s h y).trans_eq
    (pointPrice_eq _ _ _ _),H'.expanded_secant hd he hc ht x⟩

end Input

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.sum_is_B
#print axioms StableHeat.Mix.Input.differentiate_by_series
#print axioms StableHeat.Mix.Input.series_estimates

