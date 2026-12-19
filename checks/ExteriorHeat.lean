import checks.ClassicalHeat
import checks.QuotientDrift

/-! Two moving Gaussian barriers. The first controls the tail of the
initial data and the second controls diffusion across a fixed boundary. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {q : ℝ}

def shield (q d s C R t y : ℝ) :=
  C * (t+s)^(-q) * exp (-d*(y-R)^2/(t+s))

lemma shield_nn (hc : 0 ≤ C) (h : 0 < t+s) (q d R y) :
    0 ≤ shield q d s C R t y := by
  exact mul_nonneg (mul_nonneg hc (rpow_pos_of_pos h _).le) (exp_pos _).le

lemma shield_x (q d s C R t y) :
    HasDerivAt (shield q d s C R t)
      (shield q d s C R t y * (-2*d*(y-R)/(t+s))) y := by
  have hd := (((((hasDerivAt_id' y).sub_const R).pow 2).const_mul (-d)).div_const (t+s)).exp
  apply (hd.const_mul (C*(t+s)^(-q))).congr_deriv
  simp only [Pi.pow_apply,shield]
  ring

lemma shield_xx (q d s C R t y) :
    HasDerivAt (fun z => shield q d s C R t z * (-2*d*(z-R)/(t+s)))
      (shield q d s C R t y * ((-2*d*(y-R)/(t+s))^2 - 2*d/(t+s))) y := by
  have hd := (((hasDerivAt_id' y).sub_const R).const_mul (-2*d)).div_const (t+s)
  apply ((shield_x q d s C R t y).mul hd).congr_deriv
  ring

lemma shield_t (h : 0 < t+s) (q d C R y) :
    HasDerivAt (fun z => shield q d s C R z y)
      (shield q d s C R t y * (-q/(t+s)+d*(y-R)^2/(t+s)^2)) t := by
  have ht := (hasDerivAt_id' t).add_const s
  have hd := ((hasDerivAt_const t (-d*(y-R)^2)).div ht h.ne').exp
  have he := (ht.rpow_const (p := -q) (.inl h.ne')).const_mul C
  apply (he.mul hd).congr_deriv
  unfold shield
  simp only [Pi.div_apply,rpow_sub_one h.ne']
  ring

lemma shield_cont (h : 0 < r+s) (q d C R) :
    ContinuousOn (Function.uncurry (shield q d s C R)) (Ici r ×ˢ univ) := by
  rintro ⟨t,y⟩ ht
  have hp : 0 < t+s := by linarith only [h,show r ≤ t from ht.1]
  refine ContinuousAt.continuousWithinAt ?_
  unfold Function.uncurry shield
  fun_prop (disch := first | exact hp.ne' | exact Or.inl hp.ne')

def shield_classical (h : 0 < r+s) (q d C R) :
    ClassicalHeat r (shield q d s C R) where
  X t y := shield q d s C R t y * (-2*d*(y-R)/(t+s))
  XX t y := shield q d s C R t y * ((-2*d*(y-R)/(t+s))^2 - 2*d/(t+s))
  T t y := shield q d s C R t y * (-q/(t+s)+d*(y-R)^2/(t+s)^2)
  cont := shield_cont h q d C R
  dx t _ y := shield_x q d s C R t y
  dxx t _ y := shield_xx q d s C R t y
  dt t ht y := shield_t (s := s) (t := t) (by linarith) q d C R y

theorem shield_heat (h : 0 < r+s) (q d C R t y) :
    (shield_classical h q d C R).residual t y =
      shield q d s C R t y * ((d-q)/(t+s) + d*(1-2*d)*(y-R)^2/(t+s)^2) := by
  simp only [ClassicalHeat.residual,shield_classical,div_pow]
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.shield_heat
