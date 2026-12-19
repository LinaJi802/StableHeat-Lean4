import StableHeat.Heat.Semigroup

/-! Heat kernels, the Gaussian bridge identity and finite initial measures. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {f : ℝ → ℝ} {s t : ℝ}

def K (t x : ℝ) := Form.Z / √t * exp (-(x^2)/(2*t))

lemma K_meas : Measurable (Function.uncurry K) := by
  unfold Function.uncurry K
  fun_prop

lemma K_eq_pdf (ht : 0 < t) (x y : ℝ) :
    K t (x-y) = gaussianPDFReal y t.toNNReal x := by
  rw [gaussianPDFReal_def,Real.toNNReal_of_nonneg ht.le]
  simp only [NNReal.coe_mk,K,Form.Z,sqrt_mul (show 0 ≤ 2*π from by positivity)]
  ring

lemma K_pos (ht : 0 < t) (x : ℝ) : 0 < K t x :=
  mul_pos (div_pos Form.Z_pos (sqrt_pos_of_pos ht)) (exp_pos _)

lemma K_bound (ht : 0 < t) (x : ℝ) : K t x ≤ Form.Z / √t :=
  mul_le_of_le_one_right (div_pos Form.Z_pos (sqrt_pos_of_pos ht)).le
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

lemma K_even (t : ℝ) : Function.Even (K t) := by
  intro x
  simp [K]

lemma K_scale (ht : 0 < t) (x : ℝ) : K t x = Form.Z / √t * weight (x/√t) := by
  rw [K,weight,div_pow,sq_sqrt ht.le]
  congr 2
  ring

lemma K_rescale (ht : 0 ≤ t) (s x : ℝ) : K (t*s) (√t*x) = (√t)⁻¹ * K s x := by
  rcases ht.eq_or_lt with h|h
  · simp [← h,K]
  rw [K,K,sqrt_mul ht,mul_pow,sq_sqrt ht]
  have he : -(t*x^2)/(2*(t*s)) = -(x^2)/(2*s) := by
    rw [← mul_neg,show (2:ℝ)*(t*s) = t*(2*s) by ring,mul_div_mul_left _ _ h.ne']
  rw [he]
  ring

lemma K_bb (ht : 0 < t) (y : ℝ) : BB (fun x => K t (x-y)) :=
  BB.of_nonneg (by unfold K; fun_prop)
    (fun _ => (K_pos ht _).le) (fun _ => K_bound ht _)

lemma K_mass (ht : 0 < t) (y : ℝ) : (∫ x, K t (x-y)) = 1 := by
  simp_rw [K_eq_pdf ht]
  exact integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr ht).ne'

lemma K_integrable (ht : 0 < t) (y : ℝ) : Integrable fun x => K t (x-y) := by
  simp_rw [K_eq_pdf ht]
  exact integrable_gaussianPDFReal _ _

lemma P_density (hf : Measurable f) (ht : 0 < t) (x : ℝ) :
    P t f x = ∫ y, K t (y-x) * f y := by
  rw [P_gaussian hf ht.le,integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr ht).ne']
  simp only [K_eq_pdf ht,smul_eq_mul]

lemma bridge (ht : 0 < t) (hs : 0 < s) (x y z : ℝ) :
    K t (z-x) * K s (z-y) =
    K (t+s) (x-y) * K (t*s/(t+s)) (z-(s*x+t*y)/(t+s)) := by
  have hsqrt : √(t*s/(t+s)) = √t * √s / √(t+s) := by
    rw [sqrt_div (by positivity),sqrt_mul ht.le]
  have e : -((z-x)^2)/(2*t) + -((z-y)^2)/(2*s) =
      -((x-y)^2)/(2*(t+s)) + -((z-(s*x+t*y)/(t+s))^2)/(2*(t*s/(t+s))) := by
    field_simp
    ring
  unfold K
  rw [mul_mul_mul_comm,← exp_add,e, exp_add,hsqrt]
  field_simp

lemma P_K (ht : 0 ≤ t) (hs : 0 < s) (x y : ℝ) :
    P t (fun z => K s (z-y)) x = K (t+s) (x-y) := by
  rcases ht.eq_or_lt with ht|ht
  · simp [← ht]
  rw [P_density (K_bb hs y).meas ht]
  simp_rw [bridge ht hs,integral_const_mul,K_mass (show 0 < t*s/(t+s) from by positivity),mul_one]

def convolution (μ : Measure ℝ) (t x : ℝ) := ∫ y, K t (x-y) ∂μ

variable (μ : Measure ℝ) [IsFiniteMeasure μ]
lemma conv_meas : Measurable (Function.uncurry (convolution μ)) := by
  change Measurable (fun w : ℝ × ℝ => ∫ y, K w.1 (w.2-y) ∂μ)
  apply param_integral
  unfold Function.uncurry K
  fun_prop

omit [IsFiniteMeasure μ] in
lemma conv_nonneg (ht : 0 < t) (x) : 0 ≤ convolution μ t x :=
  integral_nonneg fun _ => (K_pos ht _).le

lemma K_input (ht : 0 < t) (x : ℝ) : Integrable (fun y => K t (x-y)) μ :=
  .of_bound (K_meas.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Form.Z / √t) (.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_pos (K_pos ht _)]
      exact K_bound ht _)

lemma conv_bound (ht : 0 < t) (x) :
    convolution μ t x ≤ μ.real univ * (Form.Z / √t) := by
  simpa [convolution] using integral_mono (K_input μ ht x)
    (integrable_const (Form.Z / √t)) (fun _ => K_bound ht _)

lemma slice {F : ℝ → ℝ → ℝ} (h : Measurable (Function.uncurry F)) (t : ℝ) : Measurable (F t) :=
  h.comp (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => (t,x)))

lemma conv_bb (ht : 0 < t) : BB (convolution μ t) := BB.of_nonneg
  (slice (conv_meas μ) t) (conv_nonneg μ ht) (conv_bound μ ht)

lemma P_conv (ht : 0 ≤ t) (hs : 0 < s) (x) :
    P t (convolution μ s) x = convolution μ (t+s) x := by
  unfold P convolution
  rw [integral_integral_swap]
  · exact integral_congr_ae (.of_forall fun y => P_K ht hs x y)
  apply Integrable.of_bound (C := Form.Z / √s)
  · exact (K_meas.comp (measurable_const.prodMk
      ((measurable_const.add (measurable_const.mul measurable_fst)).sub measurable_snd))).aestronglyMeasurable
  · filter_upwards with z
    simp only [Function.uncurry,Real.norm_eq_abs, abs_of_pos (K_pos hs _)]
    exact K_bound hs _

end StableHeat.Heat
