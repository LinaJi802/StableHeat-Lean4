import StableHeat.Tilted.Conditional

/-! Adapted bounded observations with small conditional drift and a small variance at early times. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}


variable {D₀ : ℝ → Ω → ℝ}

structure Watch (P : Measure Ω) (ℱ : Filtration ℝ m) (T h δ b : ℝ) (D₀ : ℝ → Ω → ℝ) : Prop where
  hT : T ∈ Icc (0:ℝ) h
  hh : 0 < h
  err : δ ∈ Icc (0:ℝ) 1
  initial : b ∈ Icc (0:ℝ) 1
  start : ∀ᵐ ω ∂P, D₀ 0 ω = b
  adapted : ∀ r ∈ Icc (0:ℝ) T, Measurable[ℱ r] (D₀ r)
  bound : ∀ r ∈ Icc (0:ℝ) T, ∀ᵐ ω ∂P, D₀ r ω ∈ Icc (0:ℝ) 1
  drift : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[ℱ s] A →
    |(∫ ω in A, D₀ t ω ∂P) - ∫ ω in A, D₀ s ω ∂P| ≤ δ*((t-s)/h)*P.real A
  moment : ∀ r ∈ Icc (0:ℝ) T, (∫ ω, (D₀ r ω - b)^2 ∂P) ≤ 8*(r/h)

lemma bounded_lp (hm : Measurable U) (h : ∀ᵐ ω ∂P, |U ω| ≤ C) : MemLp U 2 P :=
  MemLp.of_bound hm.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using h)

lemma unit_lp (hm : Measurable U) (h : ∀ᵐ ω ∂P, U ω ∈ Icc (0:ℝ) 1) : MemLp U 2 P :=
  bounded_lp hm (h.mono fun _ hw => by rw [abs_of_nonneg hw.1]; exact hw.2)

lemma second_center (hi : MemLp U 2 P) (b : ℝ) :
    (∫ ω, (U ω - b)^2 ∂P) =
      (∫ ω, U ω^2 ∂P) - 2*b*(∫ ω, U ω ∂P) + b^2 := by
  have hu := hi.integrable (by norm_num)
  have hs := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  have hm := hu.const_mul (2*b)
  have e (x : ℝ) : (x-b)^2 = x^2 - 2*b*x + b^2 := by ring
  simp only [e]
  rw [integral_add (hs.sub' hm) (integrable_const _),integral_sub hs hm,
    integral_const_mul,integral_const,probReal_univ,one_smul]

lemma double_power (ha : a ∈ Ioo (1:ℝ) 2) (hC : 0 ≤ C) : (2*C)^(a-1) ≤ 2*C^(a-1) := by
  rw [mul_rpow (by norm_num) hC]
  have hh : (2:ℝ)^(a-1) ≤ (2:ℝ)^((1:ℝ)) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [ha.2])
  rw [rpow_one] at hh
  exact mul_le_mul_of_nonneg_right hh (by positivity)

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
include q₀

lemma sensor_mean (hr : r ∈ Icc (0:ℝ) T) (hT : T ≤ 1)
    (hf : Data f) (hc : Continuous f) (hb : ∀ y, f y ≤ C) :
    |(∫ ω, sensor Y T f r ω ∂Q₀) - observe η (Heat.P T f)| ≤ 2*r*C^(a-1) := by
  let _ := q₀.prob
  have hi := q₀.sensor_diff le_rfl hr.1 hr.2 hT MeasurableSet.univ hf hc hb
  have hh : (∫ ω, sensor Y T f 0 ω ∂Q₀) = observe η (Heat.P T f) := by
    rw [← setIntegral_univ,← one_mul (observe ..),← probReal_univ (μ := Q₀),← smul_eq_mul,
      ← setIntegral_const]
    exact setIntegral_congr_ae MeasurableSet.univ ((Share.ae H.low.initial).mono fun ω hw _ =>
      by rw [sensor,hw,sub_zero])
  simpa only [Measure.restrict_univ,hh,sub_zero,probReal_univ,mul_one] using hi

lemma watch_sensor (hT : T ∈ Icc (0:ℝ) h) (hh : 0 < h) (hu : h ≤ 1)
    (hf : Data f) (hc : Continuous f) (hb : ∀ y, f y ≤ C)
    (hd : δ ∈ Icc (0:ℝ) 1) (hrate : 2*C^(a-1)*h ≤ δ) :
    Watch Q₀ ℱ T h δ (observe η (Heat.P T f)) (sensor Y T f) := by
  let _ := q₀.prob
  have hi := obs_mem η (show Data (Heat.P T f) from ⟨hf.toBB.propagate _,P_nonneg hf.nn _⟩)
  have hm (r) (hr : r ∈ Icc 0 T) : Measurable[ℱ r] (sensor Y T f r) :=
    H.obs hr.1 (hf.toBB.propagate _)
  have he (r) (hr : 0 ≤ r) : 2*r*C^(a-1) ≤ δ*(r/h) := by
    rw [← mul_div_assoc,le_div_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_right hrate hr]
  refine ⟨hT,hh,hd,hi,?_,hm,fun r _ => ae_of_all _ (sensor_mem Y hf T r),?_,?_⟩
  · filter_upwards [Share.ae H.low.initial] with ω hw
    rw [sensor,hw,sub_zero]
  · intro s t hs hst ht A hA
    exact (q₀.sensor_diff hs hst ht (hT.2.trans hu) hA hf hc hb).trans
      (mul_le_mul_of_nonneg_right (he _ (sub_nonneg.mpr hst)) measureReal_nonneg)
  · intro r hr
    have hC := (hf.nn 0).trans (hb _)
    have h₁ := (abs_le.mp (q₀.sensor_mean hr (hT.2.trans hu) hf hc hb)).1
    have h₂ := (abs_le.mp (q₀.sensor_mean hr (hT.2.trans hu)
      ⟨hf.toBB.scale 2,fun y => mul_nonneg (by norm_num) (hf.nn y)⟩
      (continuous_const.mul hc) (fun y => mul_le_mul_of_nonneg_left (hb y) (by norm_num : (0:ℝ) ≤ 2)))).2
    have hs : observe η (Heat.P T (fun y => 2*f y)) = observe η (Heat.P T f)^2 := by
      rw [show Heat.P T (fun y => 2*f y) = fun y => 2*Heat.P T f y from funext (P_scale _ _ _)]
      simp only [observe,eval_scale,sq,← exp_add]; congr 1; ring
    rw [← sensor_square,hs] at h₂
    have h₃ := (he _ hr.1).trans (mul_le_of_le_one_left (div_nonneg hr.1 hh.le) hd.2)
    have h₄ := mul_le_mul_of_nonneg_left (double_power H.ha hC)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.1)
    rw [second_center (unit_lp ((hm r hr).mono (ℱ.le _) le_rfl)
      (ae_of_all (Q₀) (sensor_mem Y hf T r)))]
    linarith only [h₂,h₄,h₃,mul_le_mul_of_nonneg_left h₁ hi.1,
      mul_le_mul_of_nonneg_right hi.2 (show 0 ≤ 2*r*C^(a-1) from
        mul_nonneg (mul_nonneg (by norm_num) hr.1) (by positivity)),div_nonneg hr.1 hh.le]

end Share
end StableHeat.Growth
