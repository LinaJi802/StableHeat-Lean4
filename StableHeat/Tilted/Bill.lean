import StableHeat.Tilted.Broad

/-! Comparison with the screening sum and recovery of the smaller marginal bound. -/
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


open Mix (grid grid_pos bill)
def screenTest (a L h ξ : ℝ) (y : ℝ) := L*h^(-p a)*window (1/32) h ξ y
lemma screenTest_data (a : ℝ) (hL : 0 < L) (hh : 0 < h) (ξ) :
    Data (screenTest a L h ξ) :=
  ⟨(window_data (by norm_num : (0:ℝ) ≤ 1/32) _ _).toBB.scale _,
    fun y => mul_nonneg (by positivity) (window_pos ..).le⟩

lemma screen_init (hL : 0 < L) (hh : 0 < h) (hT : T ∈ Icc (0:ℝ) h) (a ξ y) :
    Heat.P T (screenTest a L h ξ) y ≤
      Mix.center ξ (Mix.test a h (fun z => L*exp (-(1/64)*z^2))) y := by
  unfold screenTest
  rw [P_scale,Mix.center,Mix.test,← mul_assoc,mul_comm (h^(-p a)) L]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [heat_window (by norm_num) hh hT.1]
  have hd : (0:ℝ) < h/(1/32)/2 := by positivity
  apply (mul_le_of_le_one_left (halo_pos _ _).le (peak_mem hd hT.1).2).trans
  change _ ≤ window (1/64) h ξ y
  rw [window_halo (by norm_num) hh]
  exact halo_mono (by have := hT.1; positivity) (by linarith [hT.2]) _

lemma start_bill (hL : 0 < L) (j : ℕ) (hT : T ∈ Icc (0:ℝ) (grid (j+1))) (a ξ η) :
    1-observe η (Heat.P T (screenTest a L (grid (j+1)) ξ)) ≤ bill a L ξ j η := by
  have hh := grid_pos (j+1)
  have hf := screenTest_data a hL hh ξ
  have hg := (Mix.grid_local a hL.le le_rfl (j+1)).hg
  exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (integral_mono
    (μ := (η : Measure ℝ)) (hf.toBB.propagate T).integrable
    (Mix.center_data hg ξ).toBB.integrable (screen_init hL hh hT a ξ)))) 1

lemma scale_rate (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (hh : 0 < h) :
    2*(L*h^(-p a))^(a-1)*h = 2*L^(a-1) := by
  rw [mul_rpow hL.le (by positivity),← rpow_mul hh.le,neg_mul,p_mul ha.1,rpow_neg_one]
  field_simp

lemma Share.watch_screen (q₀ : Share H m₀) (hL : 0 < L)
    (hT : T ∈ Icc (0:ℝ) h) (hh : 0 < h) (hu : h ≤ 1)
    (hd : δ ∈ Icc (0:ℝ) 1) (hl : 2*L^(a-1) ≤ δ) (ξ) :
    Watch (shifted P X Y m₀) ℱ T h δ (observe η (Heat.P T (screenTest a L h ξ)))
      (sensor Y T (screenTest a L h ξ)) := by
  refine q₀.watch_sensor hT hh hu (screenTest_data a hL hh ξ)
    (continuous_const.mul (window_ct ..)) ?_ hd ((scale_rate H.ha hL hh).trans_le hl)
  exact fun y => mul_le_of_le_one_right (by positivity) (window_le (by norm_num) _ _ _)

lemma from_screen (hL : 0 < L) (hh : 0 < h) (hr : 1/L ≤ R)
    (he : 1/2 ≤ observe η (screenTest a L h ξ)) :
    eval η (window (1/32) h ξ) ≤ R*h^p a := by
  let x := eval η (screenTest a L h ξ)
  have hi : x ≤ 1 := by
    change 1/2 ≤ exp (-x) at he
    rw [exp_neg,← one_div] at he
    linarith [add_one_le_exp x,(one_div_le_one_div (by norm_num) (exp_pos x)).mp he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (rpow_pos_of_pos hh (p a)).le)
  unfold x screenTest at hi
  rw [eval_scale,rpow_neg hh.le] at hi
  have hp := rpow_pos_of_pos hh (p a)
  field_simp at hi ⊢
  linarith

end StableHeat.Growth
