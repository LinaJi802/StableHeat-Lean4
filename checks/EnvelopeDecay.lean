import checks.TailScale

/-! The first estimate of (4.14) for arbitrary initial data below
a Gaussian, with the exponent 5/16 in the manuscript. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def relax (a : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  (1+t)^p a * functionV a f t (√(1+t)*x)

def spreadTime (d : ℝ) := 3*(d+2)

def freeCap (a d C : ℝ) :=
  C * ((1+spreadTime d)*p a)^p a + wall a * 2^p a * exp (5/2)

lemma freeCap_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hc : 0 ≤ C) :
    0 < freeCap a d C := by
  have hw := wall_pos ha
  have hp := zero_lt_one.trans (one_lt_p ha)
  unfold freeCap spreadTime
  positivity

theorem relaxation (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hd : 0 < d) (hb : 0 < b) (hl : 1 ≤ log b) (hc : 0 ≤ C)
    (hi : ∀ y, f y ≤ C*b*halo d y) (x : ℝ) :
    relax a f (spreadTime d * log b) x ≤ freeCap a d C * exp (-(5/16)*x^2) := by
  let t := spreadTime d * log b
  have hk : 1 ≤ spreadTime d := by unfold spreadTime;linarith
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hk hl
  have hu := zero_lt_one.trans_le ht
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hw := wall_pos ha
  have hs := diffusion_wall ha hf hd hb hl hc hi ht (√(1+t)*x)
  refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ (1+t)^p a by positivity)).trans ?_
  rw [freeCap,mul_add,add_mul]
  apply add_le_add
  · rw [← mul_assoc]
    apply mul_le_mul _ (exp_le_exp.mpr (tail_loss hd hl x rfl)) (exp_pos _).le (by positivity)
    rw [show (1+t)^p a*(C/b)=C*((1+t)^p a/b) by ring]
    exact mul_le_mul_of_nonneg_left (log_cap hp hb hl (zero_le_one.trans hk)) hc
  rw [← mul_assoc,mul_left_comm _ (wall a),mul_assoc (wall a * 2^p a),← exp_add]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (amp_loss ht hp) hw.le)
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  linarith only [width_loss hd hl x (show t = 3*(d+2)*log b from rfl)]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.relaxation
