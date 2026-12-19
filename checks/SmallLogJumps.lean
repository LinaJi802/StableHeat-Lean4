import checks.LogBox

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem jump_and_density (hb : b ∈ Icc (8/9:ℝ) 1) (hD : 0 < D)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    |jump D v x z| ≤ (x/D+v)*z ∧ |tilt b D v x z-1| ≤ (x/D+v)*z := by
  obtain ⟨hw,hc⟩ := boost_bound hD hx hz
  have hu := mul_nonneg hv hz
  have hh := jump_small hu
  have h := mul_nonneg (by linarith [hb.1] : 0 ≤ b) hw
  have h₁ := mul_le_of_le_one_left hw hb.2
  have h₂ := mul_le_of_le_one_left h (sub_nonneg.mp hh.1)
  have h₃ := mul_nonneg (exp_pos (-(v*z))).le h
  rw [jump,tilt,add_mul,abs_le,abs_le]
  have hn := Real.log_nonneg (le_add_of_nonneg_right hw)
  have hp := log_one_add_le_self (by linarith : -1 < boost D x z)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [hh.2],by linarith [hh.1]⟩⟩

lemma log_exp_bound (hw : 0 ≤ w) (hv : 0 ≤ v) :
    exp (-v)*(1+w)-1-(log (1+w)-v) ≤ w^2+v^2 := by
  have hl : w ≤ (1+w)*log (1+w) := by
    have h : 0 < 1+w := by positivity
    have h' := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) h.le
    rw [mul_sub,mul_inv_cancel₀ h.ne'] at h'
    linarith only [h']
  have hu : exp (-v)*(1+v) ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos v)]
    linarith only [add_one_le_exp v]
  linarith only [hl,hu,mul_le_mul_of_nonneg_left
    (log_one_add_le_self (by linarith : -1 < w)) hw,
    mul_le_mul_of_nonneg_right (jump_small hv).2 hv,
    mul_nonneg (jump_small hv).1 hw]

theorem squared_remainders (hb : b ∈ Icc (8/9:ℝ) 1) (hD : 0 < D)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    |(tilt b D v x z-1) * jump D v x z| ≤ (x/D+v)^2*z^2 ∧
    exp (jump D v x z)-1-jump D v x z ∈ Icc 0 (((x/D)^2+v^2)*z^2) := by
  obtain ⟨hj,ht⟩ := jump_and_density hb hD hv hx hz
  obtain ⟨hw,hc⟩ := boost_bound hD hx hz
  refine ⟨?_,by linarith only [add_one_le_exp (jump D v x z)],?_⟩
  · rw [abs_mul,← mul_pow,sq]
    exact mul_le_mul ht hj (abs_nonneg _) ((abs_nonneg _).trans ht)
  rw [jump_exp hD hx hz,jump,add_mul,← mul_pow,← mul_pow]
  exact (log_exp_bound hw (mul_nonneg hv hz)).trans (add_le_add (pow_le_pow_left₀ hw hc 2) le_rfl)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.jump_and_density
#print axioms StableHeat.Growth.Sampling.log_exp_bound
#print axioms StableHeat.Growth.Sampling.squared_remainders

