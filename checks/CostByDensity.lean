import checks.RatioAlongPaths

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


local notation "Xₛ" => transported r x (scaledX a r f)
local notation "πₛ" => transported r x (scaledPi a D r x f g)
local notation "gₛ" => massRatio a D r x f g
local notation "Fₛ" => infiniteTest a r x
local notation "Iₛ" => Istar a D r (Fₛ) f g
local notation "Jₛ" => J a D r (Fₛ) f g
local notation "Yₛ" => bar a r x f (broad δ)
local notation "Rₛ" => ratio a D r x f g (fun y => broad δ y ^ dual a)
local notation "Mₛ" => (1/a)^a * ∫ v, ENNReal.toReal (Measure.rnDeriv (πₛ) (Xₛ) v) ^ a ∂Xₛ

variable {K : ℝ}
local notation "dₛ" => 8*δ*dual a
local notation "Aₛ" => fun y => spatial a C y ^ (-(dₛ))
local notation "Bₛ" => fun y => broad δ y ^ dual a
local notation "Nₛ" => ratio a D r x f g (Aₛ)
local notation "Pₛ" => ratio a D r x f g (spatial a C)

theorem DensityResult.cost (H : DensityResult a D r x C δ f g)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (hD : 0 < D)
    (hd : 0 < δ) (hb : 1 < b) (hm : Pₛ ≤ b) (h₀ : 0 < Pₛ)
    (hX : Yₛ ≤ 3*log b/b) :
    costConstant a * costScale a δ b ≤ 1 + Jₛ := by
  have hpa := zero_lt_one.trans ha.1
  have hpb := zero_lt_one.trans hb
  have ht := dual_pos ha.1
  obtain ⟨h,_,_,hJ,hJ'⟩ := H
  have hR := hJ.trans hJ'
  rw [transported_ratio S ha hr hD x (spatial_borel ha C),
    ← dual_scale ha.1] at hR
  have heq : (∫ v, (broad δ v) ^ (1-1/a) ∂πₛ) = Rₛ :=
    transported_ratio S ha hr hD x (powered_broad ha.1 hd).meas
  rw [heq] at hR
  have hₑ := (rpow_le_rpow_of_nonpos h₀ hm (neg_nonpos.mpr
    (by positivity : 0 ≤ 8*δ*dual a))).trans hR
  have h₃ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hₑ hpa.le)
    (show 0 ≤ (1/a)^a by positivity)
  rw [← rpow_mul hpb.le,show -(8*δ*dual a)*a = -(8*δ)/p a by
      rw [neg_mul,mul_assoc (8*δ),dual_mul ha.1,p,one_div,div_inv_eq_mul]
      ring] at h₃
  have h₄ := h.holder.trans h.lower
  rw [← mul_div_assoc,div_le_iff₀ (rpow_pos_of_pos h.positive _)] at h₄
  have h₁ := h₃.trans (h₄.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow h.positive.le hX (by rw [show 1/p a = a-1 by simp [p]]; linarith [ha.1]))
    (charge_budget S ha hr hD x).pos))
  have h₂ := h.upper
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hc := pos ha
  have hh := log_pos hb
  have he' := zero_lt_one.trans hb
  have ht' : 0 < (3*log b/b)^(1/p a) := by positivity
  rw [← mul_le_mul_iff_left₀ (show 0 < (comparison a+1)*p a*(3*log b/b)^(1/p a)
    by positivity),cost_scale_eq ha hb]
  exact h₁.trans ((mul_le_mul_of_nonneg_right h₂ ht'.le).trans_eq (by ring))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.DensityResult.cost

