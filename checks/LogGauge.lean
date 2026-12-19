import checks.GaussianGauge

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)
open Manuscript.Details (generator curve_rule)

lemma gauge_generator (hg : Differentiable ℝ g) (hd : Differentiable ℝ (deriv g))
    (a ε z) (ht : 0 < t) :
    generator (gauge a ε t g) z = magnify a ε t z *
      (g (√t*z)/2 + z*√t*deriv g (√t*z)/2 + t*lap g (√t*z)/2) := by
  rw [generator,(gauge_zz hg hd _ _ _ _).deriv,(gauge_z hg _ _ _ _).deriv,sq_sqrt ht.le]
  ring

lemma magnify_log (a ε z s : ℝ) :
    HasDerivAt (fun r => magnify a ε (exp r) z) (p a * magnify a ε (exp s) z) s := by
  have h := (Real.hasDerivAt_exp s).rpow_const (p := p a) (Or.inl (exp_pos s).ne')
  apply ((h.mul_const (exp (z^2/2))).mul_const (pulse a ε)).congr_deriv
  rw [magnify,rpow_sub_one (exp_pos s).ne']
  field_simp

lemma log_root (s z : ℝ) :
    HasDerivAt (fun r => √(exp r)*z) (√(exp s)*z/2) s := by
  apply (((Real.hasDerivAt_exp s).sqrt (exp_pos s).ne').mul_const z).congr_deriv
  have hs := sqrt_pos_of_pos (exp_pos s)
  field_simp
  rw [sq_sqrt (exp_pos s).le]

lemma Input.log_coordinate (H : Input a L f) (hL : 0 < L) (s z : ℝ) :
    let t := exp s
    let y := √t*z
    HasDerivAt (fun r => B a L f (exp r) (√(exp r)*z))
      ((1/2 * lap (B a L f t) y + variation a L f t y)*t + deriv (B a L f t) y*(√t*z/2)) s :=
  curve_rule (Real.hasDerivAt_exp s) (log_root s z)
    ((H.B_classical hL).dt _ (exp_pos _) _)
    (fun r => (H.B_classical hL).dx _ (exp_pos r)) (H.B_gradient hL (exp_pos s) _)

end StableHeat.Mix

#print axioms StableHeat.Mix.gauge_generator
#print axioms StableHeat.Mix.magnify_log
#print axioms StableHeat.Mix.log_root
#print axioms StableHeat.Mix.Input.log_coordinate

