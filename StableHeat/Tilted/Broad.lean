import StableHeat.Tilted.Peak

/-! Control of the location of the excess mass, using bounded Gaussians only. -/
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


lemma bounded_variation (hi : MemLp U 2 P) (hm : (∫ ω, U ω ∂P) = b)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : 0 ≤ C) (hu : ∀ᵐ ω ∂P, U ω ∈ Icc (0:ℝ) (b+C)) :
    (∫ ω, (U ω - b)^2 ∂P) ≤ C := by
  have hs := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  have hh : (∫ ω, U ω ^ 2 ∂P) ≤ ∫ ω, (b+C)*U ω ∂P := by
    refine integral_mono_ae hs ((hi.integrable (by norm_num)).const_mul _) ?_
    filter_upwards [hu] with ω h
    rw [sq]
    exact mul_le_mul_of_nonneg_right h.2 h.1
  rw [integral_const_mul,hm] at hh
  rw [second_center hi,hm]
  linarith [mul_le_of_le_one_right hc hb.2]

lemma Share.watch_location (q₀ : Share H m₀) (hp : Pin μ η m₀ ξ)
    (hT : T ∈ Icc (0:ℝ) h) (hh : 0 < h) (hu : h ≤ 1) (hd : δ ∈ Ioc (0:ℝ) 1) :
    Watch (shifted P X Y m₀) ℱ T h 0 (Heat.P T (broad δ h ξ) ξ)
      (centerMass X Y T (broad δ h ξ)) := by
  let _ := q₀.prob
  have hf := broad_data hd.1 h ξ
  have hb : ∀ y, broad δ h ξ y ≤ 1 := window_le (half_pos hd.1).le h ξ
  have hi : Heat.P T (broad δ h ξ) ξ ∈ Icc (0:ℝ) 1 :=
    ⟨P_nonneg hf.nn _ _,heat_cap hf hb _ _⟩
  have ht := hT.2.trans hu
  have hn r (hr : r ∈ Icc 0 T) := q₀.located (T := T) ⟨hr.1,hr.2.trans ht⟩ hf (heat_cap hf hb _)
  have hs := q₀.origin hp hf T
  refine ⟨hT,hh,⟨le_rfl,zero_le_one⟩,hi,hs,fun r hr => H.location T hf.toBB hr.1,hn,?_,?_⟩
  · intro s t hs hst ht' A hA
    rw [q₀.transport hs hst ht' ht hA hf,sub_self,abs_zero,zero_mul,zero_mul]
  · intro r hr
    have hm := q₀.transport le_rfl hr.1 hr.2 ht MeasurableSet.univ hf
    rw [Measure.restrict_univ,integral_congr_ae hs,integral_const,probReal_univ,one_smul] at hm
    have hj := unit_lp ((H.location T hf.toBB hr.1).mono (ℱ.le _) le_rfl) (hn r hr)
    have he := div_nonneg hr.1 hh.le
    exact (bounded_variation hj hm hi he (q₀.located ⟨hr.1,hr.2.trans ht⟩ hf
      (broad_early hd hh hr ξ))).trans (le_mul_of_one_le_left he (by norm_num))

lemma broad_split (hd : 0 < δ) (h ξ y) :
    broad δ h ξ y ≤ 1/4 + exp (12/δ)*window 2 h ξ y := by
  set x := ((y-ξ)/√h)^2
  by_cases he : 6 ≤ δ*x
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (exp_pos _).le (window_pos ..).le)
    refine le_trans (b := exp (-3)) (exp_le_exp.mpr (by change -(δ/2)*x ≤ _; linarith)) ?_
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 3])
  · refine (window_le (half_pos hd).le h ξ y).trans ?_
    apply le_add_of_nonneg_of_le (by norm_num)
    rw [window,← exp_add,one_le_exp_iff]
    change 0 ≤ 12/δ + -2*x
    have hv : 2*x ≤ 12/δ := (le_div_iff₀ hd).mpr (by linarith)
    linarith

lemma from_broad (hd : 0 < δ) (hr : 4*exp (12/δ) ≤ R)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (hp : 0 < mass μ-mass η)
    (hh : 1/2 ≤ difference μ η (broad δ h ξ)/(mass μ-mass η)) :
    (mass μ-mass η)/R ≤ difference μ η (window 2 h ξ) := by
  let A := exp (12/δ)
  have hA : 0 < A := exp_pos _
  have hv := (broad_data hd h ξ).toBB
  have hw := (window_data (by norm_num : (0:ℝ) ≤ 2) h ξ).toBB
  have ht : difference μ η (broad δ h ξ) ≤
      difference μ η (fun y => 1/4+A*window 2 h ξ y) := by
    have hu := (BB.const (1/4)).add (hw.scale A)
    rw [difference_integral ho hv,difference_integral ho hu]
    exact integral_mono hv.integrable hu.integrable (broad_split hd h ξ)
  unfold difference at ht
  rw [eval_add _ (BB.const _) (hw.scale _),
    eval_add _ (BB.const _) (hw.scale _),eval_scale,eval_scale,value_const,value_const] at ht
  refine (div_le_div_of_nonneg_left hp.le (by positivity) hr).trans ?_
  rw [div_le_iff₀ (show 0 < 4*A by positivity)]
  unfold difference at *
  unfold A at *
  linarith [(le_div_iff₀ hp).mp hh]

end StableHeat.Growth
