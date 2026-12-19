import checks.CompactWindow

/-! The constants for the two-sided comparison in (4.5) are independent
of the two initial measures, their gap, and the three sampling parameters. -/
noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 

def lo (a : ℝ) := (5/4:ℝ)^(-p a) * (γ a)^p a * exp (-2)
def hi (a D : ℝ) := (1/2:ℝ)^(-p a) * D * exp 1
def floorGap (a R D : ℝ) := exp (-(hi a D * R)) * (lo a * exp (-4*R) / 2 / (1+hi a D))

lemma lo_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < lo a := by
  have := gamma_pos ha
  unfold lo
  positivity

lemma hi_pos (hd : Roof a D) : 0 < hi a D := by
  have := hd.1
  unfold hi
  positivity

lemma floor_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : Roof a D) (R) : 0 < floorGap a R D := by
  have := lo_pos ha
  have := hi_pos hd
  unfold floorGap
  positivity

lemma tube (ha : a ∈ Ioo (1:ℝ) 2) (hd : Roof a D)
    (ht : T ∈ Icc (1/2:ℝ) (5/4)) (hx : x ∈ Icc (-1:ℝ) 1) (y) :
    lo a * window 2 1 0 y ≤ cone a T x 0 y ∧
    cone a T x 0 y ≤ hi a D * window (1/32) 1 0 y := by
  have ht' : 0 < T := lt_of_lt_of_le (by norm_num) ht.1
  have hx' : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have h₁ : (y-x)^2/T ≤ 4*y^2+4 := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) ht.1).trans ?_
    nlinarith only [hx',sq_nonneg (y+x)]
  have h₂ : y^2 ≤ 5/2*((y-x)^2/T)+2 := by
    have he := div_le_div_of_nonneg_left (sq_nonneg (y-x)) ht' ht.2
    nlinarith only [hx',sq_nonneg (y-2*x),he]
  have h₃ : exp (-2)*window 2 1 0 y ≤ StableHeat.weight ((y-x)/√T) := by
    rw [window,StableHeat.weight,sub_zero,sqrt_one,div_one,← exp_add,exp_le_exp,div_pow,
      sq_sqrt ht'.le,neg_div]
    linarith only [h₁]
  have h₄ : exp (-(1/3)*((y-x)/√T)^2) ≤ exp 1*window (1/32) 1 0 y := by
    rw [window,sub_zero,sqrt_one,div_one,← exp_add,exp_le_exp,div_pow,sq_sqrt ht'.le]
    linarith only [h₂,div_nonneg (sq_nonneg (y-x)) ht'.le]
  have hp := neg_nonpos.mpr (zero_le_one.trans (one_lt_p ha).le)
  have hl := rpow_le_rpow_of_nonpos ht' ht.2 hp
  have hu := rpow_le_rpow_of_nonpos (by norm_num) ht.1 hp
  have hg := gamma_pos ha
  rw [cone,infiniteTest,sub_zero]
  constructor
  · have hm := (mul_le_mul_of_nonneg_left h₃ (rpow_nonneg hg.le _)).trans
      ((spectral.1 a ha).lower_bound _)
    have hv := mul_le_mul hl hm (mul_nonneg (rpow_nonneg hg.le _)
      (mul_nonneg (exp_pos _).le (window_pos _ _ _ _).le)) (rpow_nonneg ht'.le _)
    rw [lo]
    linarith only [hv]
  · have hm := (hd.2 _).trans (mul_le_mul_of_nonneg_left h₄ hd.1.le)
    have hv := mul_le_mul hu hm ((spectral.1 a ha).positive _).le (by positivity)
    rw [hi]
    linarith only [hv]

lemma first_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hd : Roof a D)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (hz : mass μ - mass η = z)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (ht : T ∈ Icc (1/2:ℝ) (5/4)) (hx : x ∈ Icc (-1:ℝ) 1) :
    lo a * exp (-4*R) / 2*z ≤ difference μ η (cone a T x 0) ∧
    difference μ η (cone a T x 0) ≤ hi a D*z ∧
    eval η (cone a T x 0) ≤ hi a D * R := by
  have hf : Data (cone a T x 0) := infinite_data ha (by linarith [ht.1]) _
  have H := tube ha hd ht hx
  have hv := window_data (by norm_num : (0:ℝ) ≤ 2) 1 0
  have hw := window_data (by norm_num : (0:ℝ) ≤ 1/32) 1 0
  have hc := (hi_pos hd).le
  refine ⟨?_,?_,?_⟩
  · have he := compact_window ho hz ((eval_nn η hw.nn).trans hy) hm
    rw [difference_integral ho hv.toBB] at he
    have hg := mul_le_mul_of_nonneg_left he (lo_pos ha).le
    rw [← integral_const_mul] at hg
    rw [difference_integral ho hf.toBB]
    refine le_trans ?_ (hg.trans (integral_mono (hv.integrable.const_mul _) hf.integrable
      (fun y => (H y).1)))
    exact le_of_eq (by ring)
  · refine (diff_bound ho hf.toBB (C := hi a D) (fun y =>
      (H y).2.trans (mul_le_of_le_one_right hc (window_le (by norm_num) 1 0 y)))).trans_eq ?_
    rw [hz]
  · refine le_trans (b := eval η (fun y => hi a D * window (1/32) 1 0 y))
      (integral_mono hf.integrable (hw.integrable.const_mul _) (fun y => (H y).2)) ?_
    rw [eval_scale]
    exact mul_le_mul_of_nonneg_left hy hc

lemma exp_lower (hx : 0 ≤ x) (hc : x ≤ C) : x/(1+C) ≤ 1-exp (-x) := by
  have hh : (1+x)*exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [add_one_le_exp x]
  refine (div_le_div_of_nonneg_left hx (by positivity) (add_le_add le_rfl hc)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]

lemma initial_order (H : Twin N μ η X Y u u') :
    (η : Measure ℝ) ≤ (μ : Measure ℝ) := by
  obtain ⟨ω,ho,hx,hy⟩ := (H.order.and (H.high.initial.and H.low.initial)).exists
  simpa only [hx,hy] using ho 0 ⟨le_rfl,zero_le_one⟩

theorem start_bounds (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) (ht : t ∈ Icc (1/2:ℝ) 1) (hx : x ∈ Icc (-1:ℝ) 1) :
    start μ η a z h t x ∈ Icc (floorGap a R D) (hi a D) := by
  have hp := q.positive
  have ho := initial_order H
  have hT : t+h ∈ Icc (1/2:ℝ) (5/4) := by constructor <;> linarith [ht.1,ht.2,hh.1,hh.2]
  have hT' : 0 < t+h := by linarith [hT.1]
  obtain ⟨hl,hu,he⟩ := first_bounds H.ha hd ho q.init hy hm hT hx
  have hi' := hi_pos hd
  have hlo := lo_pos H.ha
  have hv := nonneg ho (V := cone a (t+h) x 0) (infinite_data H.ha (by linarith) _)
  have hb := exp_lower hv (hu.trans (mul_le_of_le_one_right hi'.le hz))
  constructor
  · rw [start,score_eq,le_div_iff₀ hp,floorGap]
    have hc := div_le_div_of_nonneg_right hl (by positivity : 0 ≤ 1+hi a D)
    refine le_trans ?_ (mul_le_mul (exp_le_exp.mpr (neg_le_neg he)) (hc.trans hb)
      (by positivity) (exp_pos _).le)
    exact le_of_eq (by ring)
  · rw [start,← mul_le_mul_iff_right₀ hp,mul_comm z (hi a D)]
    exact (score_bounds H.ha hp hT' ho x).2.trans hu

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.start_bounds

