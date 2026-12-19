import checks.TailWithRadius
import checks.UniformExterior


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def offsetCap (a d C : ℝ) :=
  C*√(2*d) * ((1+spreadTime d)*p a)^p a + wall a * 2^p a * exp (15/2)

lemma offsetCap_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hc : 0 ≤ C) :
    0 < offsetCap a d C := by
  have hw := wall_pos ha
  have hp := zero_lt_one.trans (one_lt_p ha)
  unfold offsetCap spreadTime
  positivity

theorem relaxation_by_shift (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hd : 0 < d) (hb : 0 < b) (hl : 1 ≤ log b) (hc : 0 ≤ C)
    (hi : ∀ y, f y ≤ C*b*halo d y) (x : ℝ) :
    relax a f (spreadTime d * log b) x ≤ offsetCap a d C * exp (-(5/16)*x^2) := by
  let t := spreadTime d * log b
  have hk : 1 ≤ spreadTime d := by unfold spreadTime;linarith
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hk hl
  have hu := zero_lt_one.trans_le ht
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hw := wall_pos ha
  have h₀ := normalized_wall ha hf hd hb (zero_le_one.trans hl) hc hi hu (√(1+t)*x)
  have hs := h₀.trans (add_le_add (shield_loss hd hb hl hc rfl x) le_rfl)
  refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ (1+t)^p a by positivity)).trans ?_
  rw [offsetCap,mul_add,add_mul]
  apply add_le_add
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [show (1+t)^p a*(C*√(2*d)/b)=C*√(2*d)*((1+t)^p a/b) by ring]
    exact mul_le_mul_of_nonneg_left (log_cap hp hb hl (zero_le_one.trans hk)) (by positivity)
  rw [← mul_assoc,mul_left_comm _ (wall a),mul_assoc (wall a * 2^p a),← exp_add]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (amp_loss ht hp) hw.le)
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  linarith only [radius_loss hd hl x (show t = spreadTime d*log b from rfl)]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.offsetCap_pos
#print axioms StableHeat.Growth.Sampling.relaxation_by_shift

