import checks.FirstOrderLoss

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
namespace Subheat
variable (U : Subheat s u)
include U

lemma first_order_slope (hs : 0 < s) (hB : ∀ t > s,
    c - B*(t-s) ≤ (P (t-s) (u s) x - u t x)/(t-s)) :
    ENNReal.ofReal (c * (2*u s x/Heat.K s x)) ≤
      liminf (fun t => ENNReal.ofReal (lossAt u s t x)) (𝓝[>] s) := by
  have hc : Tendsto (fun t => c-B*(t-s)) (𝓝[>] s) (𝓝 c) := by
    have h' : Tendsto id (𝓝[>] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id,sub_self,mul_zero,sub_zero] using
      ((h'.sub_const s).const_mul B).const_sub c
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hc.mul (U.pair_limit hs x))
  rw [← he.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [lossAt_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hB t ht)
    (U.pair_nonneg hs ht x))

theorem loss_lower (hs : 0 < s)
    (hk : ContinuousWithinAt (uncurry k) (Ici s ×ˢ univ) (s,x))
    (hn : ∀ t ≥ s, ∀ y, 0 ≤ k t y)
    (h : ∀ t > s, ∀ y, U.heat.residual t y ≤ -k t y) :
    ENNReal.ofReal (k s x * (2*u s x/Heat.K s x)) ≤
      liminf (fun t => ENNReal.ofReal (lossAt u s t x)) (𝓝[>] s) := by
  have h' : Tendsto id (𝓝[<] k s x) (𝓝 (k s x)) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (h'.mul_const (2*u s x/Heat.K s x)))
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨B,_,hh⟩ := U.local_sink hk hn hc h
  exact U.first_order_slope hs hh

end Subheat

lemma fatou_right {F : ℝ → ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ x, 0 ≤ g x)
    (hF : ∀ t > s, Measurable (F t))
    (hl : ∀ x, ENNReal.ofReal (g x) ≤
      liminf (fun t => ENNReal.ofReal (F t x)) (𝓝[>] s))
    (hi : ∀ t > s, Integrable (F t)) (hp : ∀ t > s, ∀ x, 0 ≤ F t x)
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] s, (∫ x, g x)-ε ≤ ∫ x, F t x := by
  let W := fun t => if s < t then F t else fun _ => 0
  have hw (t) : Measurable (W t) := by
    unfold W
    split
    · exact hF _ (by assumption)
    exact measurable_const
  have he (t) (ht : s < t) : W t = F t := by simp [W,ht]
  have hl' (x) : ENNReal.ofReal (g x) ≤
      liminf (fun t => ENNReal.ofReal (W t x)) (𝓝[>] s) := by
    refine (hl x).trans_eq (liminf_congr ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [he t ht]
  filter_upwards [self_mem_nhdsWithin,fatou_lower hg hn hw hl'
    (fun t ht => (he t ht).symm ▸ hi t ht) (fun t ht => (he t ht).symm ▸ hp t ht) hε]
    with t ht h
  rwa [← he t ht]

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Subheat.first_order_slope
#print axioms Manuscript.LinearEstimate.Subheat.loss_lower
#print axioms Manuscript.LinearEstimate.fatou_right

