import checks.Conditional
import StableHeat.Stay.Test
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! Conditional heat transport for the two tilted laws of (3.20) and (4.2).
We first prove the real-valued formula for bounded tests. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}

/-- All four bounds of (4.1), including the convention at zero. -/
theorem coefficient_bounds (ha : 1 < a) (hy : 0 ≤ y) (hle : y ≤ x) :
    let g := x^(1/a) - y^(1/a)
    (1/a)^a * (x-y)^a * x^(-1/p a) ≤ g^a ∧ g^a ≤ x-y ∧
    a*y^(1-1/a)*g ≤ x-y ∧ x-y ≤ a*x^(1-1/a)*g := by
  obtain ⟨h₁,h₂,_,h₄⟩ := Cut.coeff ha hy hle
  refine ⟨?_,h₁,h₂,h₄⟩
  have hp := zero_lt_one.trans ha
  rcases (hy.trans hle).eq_or_lt with e|hx
  · have he : y = 0 := le_antisymm (hle.trans e.ge) hy
    rw [he,← e,sub_zero,sub_self,zero_rpow hp.ne',mul_zero,zero_mul]
  have hh := sub_nonneg.mpr (Jump.root_mono hp hy hle)
  have hr := rpow_le_rpow (sub_nonneg.mpr hle) h₄ hp.le
  have hu := mul_le_mul_of_nonneg_left hr (rpow_nonneg
    (div_nonneg zero_le_one hp.le) a)
  refine (mul_le_mul_of_nonneg_right hu (rpow_nonneg hx.le _)).trans_eq ?_
  rw [mul_rpow (mul_nonneg hp.le (rpow_nonneg hx.le _)) hh,
    mul_rpow hp.le (rpow_nonneg hx.le _),← rpow_mul hx.le,one_div,inv_rpow hp.le,
    show -1/p a = -((1-1/a)*a) by unfold p; field_simp, Real.rpow_neg hx.le]
  have hk := rpow_pos_of_pos hp a
  have he := rpow_pos_of_pos hx ((1-1/a)*a)
  unfold root
  field_simp

variable [IsProbabilityMeasure Q]

namespace Backed
variable (W : Backed P ℱ Q D m₀)
include W

omit [IsProbabilityMeasure P] in
lemma past_measure (ht : t ∈ Icc (0:ℝ) 1) :
    Q.trim (ℱ.le t) =
      (P.withDensity fun w => ENNReal.ofReal (D t w/m₀)).trim (ℱ.le t) := by
  refine @Measure.ext _ (ℱ t) _ _ fun E hE => ?_
  rw [trim_measurableSet_eq (ℱ.le _) hE,trim_measurableSet_eq (ℱ.le _) hE,
      withDensity_apply _ (ℱ.le _ _ hE),
      ← ofReal_integral_eq_lintegral_ofReal ((W.int _ ht).div_const _).integrableOn
        (ae_restrict_of_ae ((W.nn _ ht).mono fun _ hw => div_nonneg hw W.pos.le)),
      integral_div,← W.event t ht E hE,ofReal_measureReal]

omit [IsProbabilityMeasure P] in
lemma transfer (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable[ℱ t] U)
    (hA : MeasurableSet[ℱ t] A) :
    (∫ w in A, U w ∂Q) = (∫ w in A, D t w * U w ∂P)/m₀ := by
  rw [setIntegral_trim (ℱ.le _) hm.stronglyMeasurable hA,W.past_measure ht,
    ← setIntegral_trim (ℱ.le _) hm.stronglyMeasurable hA,
    ← integral_indicator (ℱ.le _ _ hA),← integral_indicator (ℱ.le _ _ hA),
    integral_withDensity_eq_integral_toReal_smul
      (((W.read _ ht).mono (ℱ.le _) le_rfl).div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_div]
  apply integral_congr_ae
  filter_upwards [W.nn _ ht] with w hw
  rw [smul_eq_mul,ENNReal.toReal_ofReal (div_nonneg hw W.pos.le)]
  by_cases h : w ∈ A <;> simp [h,div_mul_eq_mul_div]

end Backed

def normalizedTest (X Y : Path Ω) (f : ℝ → ℝ) (t : ℝ) (w : Ω) :=
  difference (X t w) (Y t w) f / capital X Y t w

lemma difference_size (ho : (η : Measure ℝ) ≤ μ) (hf : BB f) (hb : ∀ z, |f z| ≤ C) :
    |difference μ η f| ≤ C * (mass μ - mass η) := by
  have he : difference μ η (fun _ => (1:ℝ)) = mass μ - mass η := by simp [difference]
  rw [difference_integral ho hf,← he,difference_integral ho (BB.const 1),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono hf.integrable.abs
    ((integrable_const _).const_mul _) (fun z => ?_))
  simpa using hb z

structure HeatPair (P : Measure Ω) (ℱ : Filtration ℝ m) (Q : Measure Ω)
    (X Y : Path Ω) (m₀ : ℝ) : Prop where
  weight : Backed P ℱ Q (capital X Y) m₀
  order : ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) 1, (Y t w : Measure ℝ) ≤ X t w
  orderQ : ∀ᵐ w ∂Q, ∀ t ∈ Icc (0:ℝ) 1, (Y t w : Measure ℝ) ≤ X t w
  readX : ∀ t ∈ Icc (0:ℝ) 1, Measurable[ℱ t] (X t)
  readY : ∀ t ∈ Icc (0:ℝ) 1, Measurable[ℱ t] (Y t)

namespace HeatPair
variable (B : HeatPair P ℱ Q X Y m₀)
include B

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma read (ht : t ∈ Icc (0:ℝ) 1) (hf : BB f) : Measurable[ℱ t] (normalizedTest X Y f t) :=
  (((eval_meas hf).comp (B.readX _ ht)).sub
    ((eval_meas hf).comp (B.readY _ ht))).div (B.weight.read _ ht)

omit [IsProbabilityMeasure P] in
lemma integrable (ht : t ∈ Icc (0:ℝ) 1) (hf : BB f) : Integrable (normalizedTest X Y f t) Q := by
  obtain ⟨C,hC⟩ := hf.bound
  refine .of_bound ((B.read ht hf).mono (ℱ.le _) le_rfl).aestronglyMeasurable C ?_
  filter_upwards [B.weight.positive ht,B.orderQ] with w hw ho
  rw [Real.norm_eq_abs,normalizedTest,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact difference_size (ho t ht) hf hC

omit [IsProbabilityMeasure P] in
lemma change_measure (ht : t ∈ Icc (0:ℝ) 1) (hf : BB f) (hA : MeasurableSet[ℱ t] A) :
    (∫ w in A, normalizedTest X Y f t w ∂Q) = (∫ w in A, difference (X t w) (Y t w) f ∂P)/m₀ := by
  rw [B.weight.transfer ht (B.read ht hf) hA]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [B.order,B.weight.nn _ ht] with w ho hn
  rcases hn.eq_or_lt with e|e
  · obtain ⟨C,hC⟩ := hf.bound
    have h := difference_size (ho t ht) hf hC
    change 0 = capital X Y t w at e
    rw [← e,zero_mul]
    unfold capital at e
    rw [← e,mul_zero] at h
    exact (abs_nonpos_iff.mp h).symm
  · exact mul_div_cancel₀ _ e.ne'

omit [IsProbabilityMeasure P] in
lemma conditional (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hf : BB f)
    (he : ∀ A, MeasurableSet[ℱ s] A → (∫ w in A, difference (X t w) (Y t w) f ∂P) =
      ∫ w in A, difference (X s w) (Y s w) (Heat.P (t-s) f) ∂P) :
    Q[normalizedTest X Y f t | ℱ s] =ᵐ[Q] normalizedTest X Y (Heat.P (t-s) f) s := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (B.integrable ht' hf) (fun _ _ _ => (B.integrable hs' (hf.propagate _)).integrableOn)
    ?_ (B.read hs' (hf.propagate _)).aestronglyMeasurable).symm
  intro A hA _
  rw [B.change_measure hs' (hf.propagate _) hA,
    B.change_measure ht' hf (ℱ.mono hst _ hA),he A hA]

end HeatPair

lemma Share.asPair (W : Share H m₀) :
    HeatPair P ℱ (shifted P X Y m₀) X Y m₀ :=
  ⟨W.backed,H.order,Share.ae H.order,fun t ht => H.high.adapted t ht.1,
    fun t ht => H.low.adapted t ht.1⟩

/-- Equation (4.2), bounded nonnegative tests. -/
theorem Share.heat_identity (W : Share H m₀) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (hf : Data f) :
    let Q₀ := shifted P X Y m₀
    Q₀[normalizedTest X Y f t | ℱ s] =ᵐ[Q₀] normalizedTest X Y (Heat.P (t-s) f) s := by
  let _ := W.prob
  exact W.asPair.conditional hs hst ht hf.toBB (fun _ hA => H.diff_set hs hst ht hA hf)

open Cloud Cut
lemma CutPair (G : Couple a d μ η m₀) :
    HeatPair (Cloud.base a) (Cloud.flow a) (biased a d μ η m₀) (state a d μ) (state a d η) m₀ :=
  ⟨G.backed,G.ordered.mono fun _ h t _ => h t,
    (Share.ae G.ordered).mono fun _ h t _ => h t,
    fun _ _ => Cut.adapted ..,fun _ _ => Cut.adapted ..⟩

/-- Equation (3.20), bounded Borel tests including signed tests. -/
theorem cutoff_heat (G : Couple a d μ η m₀) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (hf : BB f) :
    let Q₀ := biased a d μ η m₀
    let π₀ := normalizedTest (state a d μ) (state a d η)
    Q₀[π₀ f t | Cloud.flow a s] =ᵐ[Q₀] π₀ (Heat.P (t-s) f) s := by
  let _ := G.prob
  exact (CutPair G).conditional hs hst ht hf (fun _ hA => heat_tested G.ha G.hd μ η hf hs hst hA)

end StableHeat.Growth

#print axioms StableHeat.Growth.coefficient_bounds
#print axioms StableHeat.Growth.cutoff_heat
#print axioms StableHeat.Growth.Share.heat_identity

