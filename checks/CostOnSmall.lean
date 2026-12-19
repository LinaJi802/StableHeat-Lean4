import checks.JensenCost

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The penultimate estimate of Step 5, with an explicit positive
coefficient independent of the window, b and the sample point. -/

def costConstant (a : ℝ) :=
  (1/a)^a / (((comparison a+1)*p a) * (3:ℝ)^(1/p a))
def costScale (a δ b : ℝ) :=
  b^((1-8*δ)/p a)*(log b)^(-(1/p a))

lemma cost_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < costConstant a := by
  have hc := pos ha
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hv := zero_lt_one.trans ha.1
  unfold costConstant
  positivity

lemma costScale_pos (hb : 1 < b) (a δ) : 0 < costScale a δ b := by
  have he := zero_lt_one.trans hb
  have hh := log_pos hb
  unfold costScale
  positivity

lemma cost_scale_eq (ha : a ∈ Ioo (1:ℝ) 2) (hb : 1 < b) (δ) :
    costConstant a * costScale a δ b * ((comparison a+1)*p a*(3*log b/b)^(1/p a)) =
      (1/a)^a * b^(-(8*δ)/p a) := by
  have he := zero_lt_one.trans hb
  have hh := log_pos hb
  have hc := pos ha
  have hp := zero_lt_one.trans (one_lt_p ha)
  have h₁ := rpow_pos_of_pos hh (1/p a)
  have h₂ := rpow_pos_of_pos he (1/p a)
  rw [costConstant,costScale,div_rpow (by positivity) he.le,mul_rpow (by positivity) hh.le,
    rpow_neg hh.le,show (1-8*δ)/p a = -(8*δ)/p a + 1/p a by ring,rpow_add he]
  field_simp

lemma star_upper (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1) :
    let V := infiniteTest a r x
    Istar a D r V f g ≤ ((comparison a+1)*p a)*(1+J a D r V f g) := by
  obtain ⟨_,_,hb,hj,hc⟩ := gcost S ha hr he hD
  refine (hc hu).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (pos ha).le zero_le_one)
  linarith only [hb.2,mul_le_mul_of_nonneg_right (one_lt_p ha).le hj.1]

theorem Confining.cost_on_small {K : ℝ} (H : Confining a C K)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D)
    (hd : 0 < δ) (hb : 1 < b) (hm : ratio a D r x f g (spatial a C) ≤ b)
    (hX : bar a r x f (broad δ) ≤ 3*log b/b) (hu : D ≤ 1) :
    costConstant a * costScale a δ b ≤ 1 + J a D r (infiniteTest a r x) f g := by
  have h₁ := H.cost_power S ha hr he hD hd hb hm hX
  have h₂ := star_upper S ha hr he hD hu
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hc := pos ha
  have hh := log_pos hb
  have he' := zero_lt_one.trans hb
  have ht : 0 < (3*log b/b)^(1/p a) := by positivity
  rw [← mul_le_mul_iff_left₀ (show 0 < (comparison a+1)*p a*(3*log b/b)^(1/p a)
    by positivity),cost_scale_eq ha hb]
  exact h₁.trans ((mul_le_mul_of_nonneg_right h₂ ht.le).trans_eq (by ring))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.cost_pos
#print axioms StableHeat.Growth.Sampling.cost_scale_eq
#print axioms StableHeat.Growth.Sampling.star_upper
#print axioms StableHeat.Growth.Sampling.Confining.cost_on_small

