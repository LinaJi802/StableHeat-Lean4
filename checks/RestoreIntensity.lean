import checks.CovarianceIdentity

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A E : ℝ → ℝ}

lemma restore_point (hb : b ∈ Icc (0:ℝ) 1) (hD : 0 < D) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hc : 0 ≤ c) (hm : 0 ≤ w) :
    (c-w)*(x/D*z)*(tilt b D v x z/(1+x/D*z)-1) -
    (c-w)*(x/D*z)*(exp (-(v*z))-1) ≤ w*quadratic (x/D*z) := by
  have hh := (penalty_bound hb.2 hD hv hx hz hb.1).2
  obtain ⟨hn,hu⟩ := boost_bound hD hx hz
  have he : tilt b D v x z / (1+x/D*z) ≤ exp (-(v*z)) := by
    rw [div_le_iff₀ (by positivity : 0 < 1+x/D*z),tilt]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((mul_le_of_le_one_left hn hb.2).trans hu)) (exp_pos _).le
  have ht := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ c*(x/D*z))
  unfold penalty levyFirst at hh
  linarith only [ht,mul_le_mul_of_nonneg_left hh hm]

lemma quad_exact_full (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hD : 0 < D) (r) :
    regular a V f g (quadKernel D) ∧
    full a r V f g (quadKernel D) = Istar a D r V f g * quadConstant a := by
  have hi := quad_weight S ha hv hD (measurable_const (a := (1:ℝ)))
    (fun _ => zero_le_one) (by simpa only [one_mul] using star_int S ha hv hD)
  simp only [scaledField,one_mul] at hi
  rw [full,hi.2,Istar,mul_assoc]
  exact ⟨hi.1.congr (ae_of_all _ fun _ => one_mul _),rfl⟩

theorem restore_integral (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : b ∈ Icc (0:ℝ) 1) (hr : 0 < r) (hD : 0 < D)
    (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    let V := infiniteTest a r x
    (∫ q, ratioJump a b D V f g A q ∂dI a r) -
    (∫ q, linearJump a D V f g A q ∂dI a r) ≤
      PiD D V f g A * (Istar a D r V f g * quadConstant a) := by
  have hv := infinite_data ha hr x
  have hm := ratio_nn S hv hD hAn
  have hi := (ratio_integral S ha hb hv hD hA hAn hVA hr.le).1
  have hj := (covariance_identity S ha hr hD hA hAn hVA).1
  obtain ⟨hk,he⟩ := quad_exact_full S ha hv hD r
  let m := PiD D (infiniteTest a r x) f g A
  unfold regular at hk
  have hu : (ratioJump a b D (infiniteTest a r x) f g A - linearJump a D
      (infiniteTest a r x) f g A) ≤ᵐ[marks a] fun q =>
      m * field a (infiniteTest a r x) f g (quadKernel D) q := by
    filter_upwards [ordered_marks S a] with q hq
    exact restore_point hb hD (bg_nn S hv a q.1) (dx_nn S ha hv hq.1)
      hq.2.le (hAn q.1) hm
  have ht := integral_mono_ae (hi.sub hj) (hk.const_mul m) hu
  rw [integral_sub' hi hj,integral_const_mul] at ht
  dsimp only
  rw [dI,integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hr.le,smul_eq_mul,
    smul_eq_mul,← mul_sub,← he,full,mul_left_comm (PiD ..)]
  exact mul_le_mul_of_nonneg_left ht hr.le

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.restore_point
#print axioms StableHeat.Growth.Sampling.quad_exact_full
#print axioms StableHeat.Growth.Sampling.restore_integral

