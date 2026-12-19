import checks.ExtensionTest

/-! Comparison with a spatially constant solution at every time θ ≥ 0. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def denom (a C b t : ℝ) := 1 + C*b^(1/p a)*(exp t-1)
def ceilingRate (a C b t : ℝ) := p a*C*b^(1/p a)*exp t / denom a C b t
def scaleCap (a D : ℝ) := (a-1)*D^(a-1)

lemma p_recip (a : ℝ) : 1/p a = a-1 := by simp [p]
lemma denom_ge (hc : 0 < C) (hb : 0 < b) (ht : 0 ≤ t) (a) : 1 ≤ denom a C b t :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_exp_iff.mpr ht)))
lemma scaleCap_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < D) : 0 < scaleCap a D :=
  mul_pos (sub_pos.mpr ha.1) (rpow_pos_of_pos hd _)

lemma cap_calc (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < D) (hb : 0 < b)
    (ht : 0 ≤ t) :
    (exp (p a*t)*constantV a (D*b) (exp t-1))^(1/p a) = ceilingRate a (scaleCap a D) b t := by
  have he := sub_nonneg.mpr (one_le_exp_iff.mpr ht)
  have hx := mul_pos hd hb
  have hj := constantV_arg ha.1 hx he
  rw [p_recip,constantV,mul_rpow (exp_pos _).le (rpow_pos_of_pos hj _).le,
    ← rpow_mul hj.le,neg_mul,p_mul ha.1,rpow_neg_one,← exp_mul,mul_right_comm,p_mul ha.1,one_mul,
    ceilingRate,denom,p_recip,scaleCap,show 1-a = -(a-1) by ring,
    rpow_neg hx.le,mul_rpow hd.le hb.le,← div_eq_mul_inv]
  have h₀ := sub_pos.mpr ha.1
  have h₁ := rpow_pos_of_pos hd (a-1)
  have h₂ := rpow_pos_of_pos hb (a-1)
  have h₃ : 0 < (D^(a-1)*b^(a-1))⁻¹ + (a-1)*(exp t-1) := by positivity
  have h₄ : 0 < 1+(a-1)*D^(a-1)*b^(a-1)*(exp t-1) := by positivity
  rw [div_eq_div_iff h₃.ne' h₄.ne',p]
  field_simp

lemma enlarged_cap (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hD : 0 < D)
    (hb : 0 < b) (h : ∀ x, plusTest a b δ x ≤ D*b) (ht : 0 ≤ t) (x) :
    (enlarged a b δ t x)^(1/p a) ≤ ceilingRate a (scaleCap a D) b t := by
  have hf := plus_data ha hb.le hd
  have hx := mul_pos hD hb
  rw [← cap_calc ha hD hb ht,enlarged]
  refine rpow_le_rpow (mul_nonneg (exp_pos _).le ((hf.sol ha _).nn _)) ?_
    (by rw [p_recip];linarith [ha.1])
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases ht.eq_or_lt with e|h₁
  · rw [← e,exp_zero,sub_self,functionV_nonpos le_rfl,constantV_zero ha.1 hx]
    exact h _
  exact hf.constant_bound ha hx h (sub_pos.mpr (one_lt_exp_iff.mpr h₁)) _

def guardTest (a C y : ℝ) := bell y + C * StableHeat.F a y

/-- The two bounds in (4.14). A bound at every x is used for the supremum. -/
theorem gw (ha : a ∈ Ioo (1:ℝ) 2) (hd : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ C > 0, ∃ D > 0, ∀ b > exp 1,
      (∀ A ≥ 0, ∀ x, enlarged a b δ (period δ b) x ≤ D * guardTest a A x) ∧
      (∀ t ≥ 0, ∀ x, enlarged a b δ t x ^ (1/p a) ≤ ceilingRate a C b t) := by
  obtain ⟨B,hB,hh⟩ := plus_envelope ha hd
  obtain ⟨D,hD,ht⟩ := gw_tail ha hd
  refine ⟨scaleCap a B,scaleCap_pos ha hB,D,hD,fun b hb => ⟨?_,?_⟩⟩
  · intro A hA x
    apply (ht b hb x).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply le_add_of_le_of_nonneg _ (mul_nonneg hA ((spectral.1 a ha).positive _).le)
    exact exp_le_exp.mpr (by linarith [sq_nonneg x])
  intro t hr x
  have hp := (exp_pos _).trans hb
  have hu := (one_le_exp_iff.mpr zero_le_one).trans hb.le
  exact enlarged_cap ha hd.1 hB hp (fun y =>
    (hh b hu y).trans (mul_le_of_le_one_right (mul_pos hB hp).le (halo_le (inv_pos.mpr hd.1) y)))
      hr x

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.gw
