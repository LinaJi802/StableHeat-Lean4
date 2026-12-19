import checks.QuadraticCorrection

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
lemma fatou_lower {F : ℝ → ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ x, 0 ≤ g x)
    (hF : ∀ t, Measurable (F t))
    (hl : ∀ x, ENNReal.ofReal (g x) ≤
      liminf (fun t => ENNReal.ofReal (F t x)) (𝓝[>] s))
    (hi : ∀ t > s, Integrable (F t)) (hp : ∀ t > s, ∀ x, 0 ≤ F t x)
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] s, (∫ x, g x)-ε ≤ ∫ x, F t x := by
  have h := lintegral_liminf_le (u:=𝓝[>] s) (μ:=volume)
    (f:=fun t x => ENNReal.ofReal (F t x)) (fun t => (hF t).ennreal_ofReal)
  have hw := (lintegral_mono (μ:=volume) hl).trans h
  rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hn)] at hw
  by_cases hz : 0 < ∫ x, g x
  · have hb := eventually_lt_of_lt_liminf
      (((ENNReal.ofReal_lt_ofReal_iff hz).mpr (sub_lt_self _ hε)).trans_le hw)
    filter_upwards [self_mem_nhdsWithin,hb] with t ht ht'
    rw [← ofReal_integral_eq_lintegral_ofReal (hi t ht) (ae_of_all _ (hp t ht))] at ht'
    exact (lt_of_not_ge fun h' => ht'.not_ge (ENNReal.ofReal_le_ofReal h')).le
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((sub_lt_self _ hε).le.trans (not_lt.mp hz)).trans (integral_nonneg (hp t ht))

def lossAt (u : SpaceTime) (s t x : ℝ) :=
  (P (t-s) (u s) x ^ 2 - u t x ^ 2)/Heat.K t x/(t-s)

def stepPair (u : SpaceTime) (s t x : ℝ) :=
  (P (t-s) (u s) x + u t x) / Heat.K t x

lemma lossAt_eq (u : SpaceTime) (s t x : ℝ) :
    lossAt u s t x =
      (P (t-s) (u s) x - u t x)/(t-s) * stepPair u s t x := by
  unfold lossAt stepPair
  ring

lemma loss_meas (hs : Measurable (u s)) (ht : Measurable (u t)) :
    Measurable (lossAt u s t) := by
  have hk := K_meas.comp (measurable_const (a:=t) |>.prodMk (measurable_id' (α:=ℝ)))
  exact ((((P_meas hs _).pow_const (2:ℕ)).sub (ht.pow_const (2:ℕ))).div hk).div_const _

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.fatou_lower
#print axioms Manuscript.LinearEstimate.lossAt
#print axioms Manuscript.LinearEstimate.stepPair
#print axioms Manuscript.LinearEstimate.lossAt_eq
#print axioms Manuscript.LinearEstimate.loss_meas

