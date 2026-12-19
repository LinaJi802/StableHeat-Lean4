import checks.NegativePower

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A small mass tested against f and the bound Π(f₀) ≤ b
give a lower bound for the cost, via the two preceding inequalities. -/

namespace Confining
variable {K : ℝ} (H : Confining a C K)
include H

lemma small_moment (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D)
    (hd : 0 < δ) (hb : 1 < b) (hm : ratio a D r x f g (spatial a C) ≤ b) :
    b^(-(8*δ*dual a)) ≤ ratio a D r x f g (fun y => broad δ y ^ dual a) := by
  have hp := dual_pos ha.1
  have hb' := zero_lt_one.trans hb
  have ht : Data (fun y => broad δ y ^ dual a) := by
    have hh : (fun y => broad δ y ^ dual a) = broad (δ*dual a) := by
      funext y
      rw [broad,broad,← exp_mul]
      ring_nf
    rw [hh]
    exact broad_data (mul_pos hd hp)
  refine weighted_below S (infinite_data ha hr x) he hD (spatial_data ha H.positive.le hr x)
    (centered_data ht r x) (by positivity) hb' hm
    (fun y => zero_lt_one.trans_le (H.one _)) ?_
  intro y
  refine (rpow_le_rpow_of_nonpos (exp_pos _) (H.lower (coord r x y))
    (neg_nonpos.mpr (by positivity : 0 ≤ 8*δ*dual a))).trans_eq ?_
  change _ = broad δ (coord r x y) ^ dual a
  rw [broad,← exp_mul,← exp_mul]
  ring_nf

theorem cost_power (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D)
    (hd : 0 < δ) (hb : 1 < b) (hm : ratio a D r x f g (spatial a C) ≤ b)
    (hX : bar a r x f (broad δ) ≤ 3*log b/b) :
    (1/a)^a * b^(-(8*δ)/p a) ≤
      Istar a D r (infiniteTest a r x) f g * (3*log b/b)^(1/p a) := by
  have hp := zero_lt_one.trans ha.1
  have hb' := zero_lt_one.trans hb
  have h₁ := H.small_moment S ha hr he hD hd hb hm
  have h₂ := ratio_holder S ha hr hD x (broad_data hd)
  have h₃ := (charge_budget S ha hr hD x).pos
  have h₄ : 0 ≤ bar a r x f (broad δ) := integral_nonneg fun y =>
    mul_nonneg (S.high.nn y) ((zoom_data (broad_data hd) hr a x).nn y)
  have h₅ := rpow_le_rpow
    (show 0 ≤ (1/a)*b^(-(8*δ*dual a)) by positivity)
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) hp.le
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul hb'.le,
    show -(8*δ*dual a)*a = -(8*δ)/p a by
      rw [neg_mul,mul_assoc (8*δ),dual_mul ha.1,p,one_div,div_inv_eq_mul]
      ring] at h₅
  exact h₅.trans (h₂.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow h₄ hX (by rw [show 1/p a = a-1 by simp [p]]; linarith [ha.1])) h₃))

end Confining

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Confining.small_moment
#print axioms StableHeat.Growth.Sampling.Confining.cost_power

