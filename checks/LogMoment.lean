import checks.LogJump

/-! Scaling and integrability over the full mark space, including the tail
of (1+λ) log²(1+λ). All identities include zero coefficients. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma scale_int (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ c)
    (hm : Measurable f) (hf : Integrable f (nu a)) (hz : f 0 = 0) (hn : ∀ z > 0, 0 ≤ f z) :
    Integrable (fun z => f (c*z)) (nu a) ∧
      (∫ z, f (c*z) ∂nu a) = c^a * ∫ z, f z ∂nu a := by
  rcases hc.eq_or_lt with e|hc
  · simp [← e,hz,zero_rpow (zero_lt_one.trans ha.1).ne']
  have hi : Integrable (fun z => f (c*z)) (nu a) := by
    refine ⟨(hm.comp (measurable_const.mul measurable_id')).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ((Levy.ae_pos a).mono fun _ h => hn _ (mul_pos hc h))).mpr ?_⟩
    have he := hf.lintegral_lt_top
    rw [Levy.dilate hc a hm.ennreal_ofReal] at he
    exact ENNReal.lt_top_of_mul_ne_top_right he.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact ⟨hi,real_dilate hc hm hf hi hn⟩

lemma power_tail (ha : a ∈ Ioo (1:ℝ) 2) (ht : t < a) :
    IntegrableOn (fun z : ℝ => z^t) (Ioi 1) (nu a) := by
  apply Integrable.of_integral_ne_zero
  rw [Levy.integral_Ioi ha zero_lt_one]
  have he : (∫ z in Ioi (1:ℝ), z^(-1-a)*z^t) =
      ∫ z in Ioi (1:ℝ), z^(-1-a+t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    rw [Real.rpow_add (zero_lt_one.trans hz)]
  rw [he,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,one_rpow]
  have := Levy.c_pos ha
  exact mul_ne_zero this.ne' (div_ne_zero (by norm_num) (by linarith))

lemma log_tail (hδ : 0 < δ) (hz : 1 ≤ z) :
    logSquare z ≤ (2^(1+2*δ)/δ^2)*z^(1+2*δ) := by
  have hp := zero_lt_one.trans_le hz
  have hh : 0 < 1+z := by positivity
  have hb := pow_le_pow_left₀ (log_nonneg (le_add_of_nonneg_right hp.le))
    (log_le_rpow_div hh.le hδ) 2
  refine (mul_le_mul_of_nonneg_left hb hh.le).trans ?_
  rw [div_pow,← rpow_mul_natCast hh.le,mul_div_assoc',show δ*(↑(2:ℕ):ℝ) = 2*δ by push_cast;ring,
    ← Real.rpow_one_add' hh.le (by positivity),div_mul_eq_mul_div,
    ← Real.mul_rpow (by norm_num) hp.le]
  exact div_le_div_of_nonneg_right (rpow_le_rpow hh.le (by linarith) (by positivity)) (by positivity)

lemma log_int (ha : a ∈ Ioo (1:ℝ) 2) : Integrable logSquare (nu a) := by
  let δ := (a-1)/4
  have hd : 0 < δ := by unfold δ; linarith [ha.1]
  have hj := (power_tail ha (t := 1+2*δ) (by unfold δ; linarith [ha.1])).integrable_indicator
    measurableSet_Ioi
  have hh : IntegrableOn (fun z : ℝ => z^2) (Ioc 0 1) (nu a) := by
    apply Integrable.of_integral_ne_zero
    rw [Levy.small ha zero_lt_one]
    have := Levy.c_pos ha
    have := sub_pos.mpr ha.2
    positivity
  have hm : Measurable logSquare := by unfold logSquare; fun_prop
  refine (((hh.integrable_indicator measurableSet_Ioc).const_mul 2).add
    (hj.const_mul (2^(1+2*δ)/δ^2))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Levy.ae_pos a] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (logSquare_nn hz.le),Pi.add_apply]
  by_cases he : z ≤ 1
  · rw [indicator_of_mem (show z ∈ Ioc (0:ℝ) 1 from ⟨hz,he⟩),
      indicator_of_notMem (show z ∉ Ioi (1:ℝ) by exact not_lt.mpr he),mul_zero,add_zero]
    exact mul_le_mul (by linarith : 1+z ≤ 2)
      (pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ 1+z))
        (log_one_add_le_self (by linarith : -1 < z)) 2) (sq_nonneg _) (by norm_num)
  · rw [indicator_of_notMem (show z ∉ Ioc (0:ℝ) 1 from fun hh => he hh.2),
      indicator_of_mem (show z ∈ Ioi (1:ℝ) from lt_of_not_ge he),mul_zero,zero_add]
    exact log_tail hd (le_of_not_ge he)

def logConstant (a : ℝ) := ∫ z, logSquare z ∂nu a
def quadConstant (a : ℝ) := ∫ z, quadratic z ∂nu a

lemma log_scaled (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ c) :
    Integrable (fun z => logSquare (c*z)) (nu a) ∧
      (∫ z, logSquare (c*z) ∂nu a) = c^a * logConstant a :=
  scale_int ha hc (by unfold logSquare; fun_prop) (log_int ha)
    (by simp [logSquare]) (fun _ hz => logSquare_nn hz.le)

lemma quad_scaled (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ c) :
    Integrable (fun z => quadratic (c*z)) (nu a) ∧
      (∫ z, quadratic (c*z) ∂nu a) = c^a * quadConstant a := by
  have hm : Measurable quadratic := by unfold quadratic; fun_prop
  apply scale_int ha hc hm _ (by simp [quadratic]) (fun _ hz => quad_nn hz.le)
  refine ((Ito.κ_int ha zero_le_one).const_mul 16).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Levy.ae_pos a] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (quad_nn hz.le),one_mul]
  exact (quad_cost hz.le).1.trans (Ito.cost_κ hz.le)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.log_scaled
#print axioms StableHeat.Growth.Sampling.quad_scaled

