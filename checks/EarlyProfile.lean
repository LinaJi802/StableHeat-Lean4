import checks.SmallTestPair

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}
variable {L h : ℝ}

lemma early_change (M : Model a) (he : ε ∈ Ioc (0:ℝ) 1)
    (hf : Data f) (J : Local a R L h g) (ht : 0 < t) (z) :
    |wScaled a ε f t z - wScaled a ε (fun y => f y+g y) t z| ≤
      (a*L^(a-1)*(t/h))*wScaled a ε f t z := by
  have ha := zero_lt_one.trans M.ha.1
  have hp := J.hh
  have hL := J.hL
  have hq := he.1
  have hc := B_before M.ha he hf J ht (√t*z)
  have hm := B_mono M.ha he hf J.hg ht (√t*z)
  have ht₁ := (terminal_data M.ha he.1 ht hf).nn (√t*z)
  have ht₂ := (terminal_data M.ha he.1 ht (hf.add J.hg)).nn (√t*z)
  have hh := loss' (by positivity) ht₁ ht₂ hc
  have hs (k : ℝ → ℝ) : wScaled a ε k t z =
      ((t/ε)^ρ a (Lambda a)*(t^p a * exp (z^2/2)*pulse a ε))*B a (pulse a ε) k t (√t*z) := by
    rw [wScaled,wz,mul_assoc ((t/ε)^ρ a (Lambda a))]
  have hv := pulse_pos a hq
  rw [hs,hs,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm),
    abs_of_nonneg (by positivity),mul_left_comm (a*L^(a-1)*(t/h))]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem early_norm (M : Model a) (he : ε ∈ Ioc (0:ℝ) 1) (ht : ε ≤ t)
    (hf : Data f) (J : Local a R L h g) :
    ‖profileVector a ε t f - profileVector a ε t (fun y => f y+g y)‖ ≤
      (a*L^(a-1)*(t/h))*‖profileVector a ε t f‖ := by
  have ha := zero_lt_one.trans M.ha.1
  have hp := J.hh
  have hL := J.hL
  have ht' := he.1.trans_le ht
  have hc : 0 ≤ a*L^(a-1)*(t/h) := by positivity
  have h₁ := profile_ae M he ht hf
  have h₂ := profile_ae M he ht (hf.add J.hg)
  have h₃ := subtract_ae h₁ h₂
  have hm := (Lp.memLp _).ae_eq h₁
  apply compare_norm h₃ h₁ hc
  have hh := normSq_mono ((Lp.memLp _).ae_eq h₃) (hm.const_mul _) (early_change M he hf J ht')
  rw [gauged_sq_mul] at hh
  exact hh

end StableHeat.Gap

#print axioms StableHeat.Gap.early_change
#print axioms StableHeat.Gap.early_norm

