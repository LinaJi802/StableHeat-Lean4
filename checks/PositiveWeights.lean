import checks.ConditionalWeight

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}

/-- A nonnegative martingale on the open-ended time interval. -/
structure Fair (P : Measure Ω) (ℱ : Filtration ℝ m) (T : ℝ) (U : Track Ω) : Prop where
  nonneg : ∀ t ∈ Ico (0:ℝ) T, ∀ w, 0 ≤ U t w
  read : ∀ t ∈ Ico (0:ℝ) T, Measurable[ℱ t] (U t)
  int : ∀ t ∈ Ico (0:ℝ) T, Integrable (U t) P
  law : ∀ s t, 0 ≤ s → s ≤ t → t < T → ∀ W, Weight ℱ P s W →
    (∫ w, W w * U t w ∂P) = ∫ w, W w * U s w ∂P

lemma truncation_limit (hw : Measurable[ℱ s] W) (hn : ∀ w, 0 ≤ W w)
    {f : Ω → ℝ} (hi : Integrable f P) (hf : ∀ w, 0 ≤ f w) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (∫ w, min (n:ℝ) (W w)*f w ∂P)) atTop
      (𝓝 (∫⁻ w, ENNReal.ofReal (W w*f w) ∂P)) := by
  have hc (n : ℕ) : Weight ℱ P s (fun w => min (n:ℝ) (W w)) := by
    refine ⟨Measurable.min measurable_const hw,n,ae_of_all _ fun w => ?_⟩
    rw [abs_of_nonneg (le_min (Nat.cast_nonneg _) (hn w))]
    exact min_le_left _ _
  have hp (n : ℕ) (w) := mul_nonneg (le_min (Nat.cast_nonneg n) (hn w)) (hf w)
  simp_rw [show ∀ n : ℕ, ENNReal.ofReal (∫ w, min (n:ℝ) (W w)*f w ∂P) =
      ∫⁻ w, ENNReal.ofReal (min (n:ℝ) (W w)*f w) ∂P from fun n =>
    ofReal_integral_eq_lintegral_ofReal ((hc n).prod_int hi) (ae_of_all _ (hp n))]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n => ((hc n).prod_int hi).aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun w i j h => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_min (Nat.cast_le.mpr h) le_rfl) (hf w))) ?_
  refine ae_of_all _ fun w => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (W w))] with n hn
  rw [min_eq_right hn]

theorem Fair.weighted (h : Fair P ℱ T U) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T)
    (hw : Measurable[ℱ s] W) (hn : ∀ w, 0 ≤ W w)
    (hi : Integrable (fun w => W w * U s w) P) :
    Integrable (fun w => W w * U t w) P ∧
      (∫ w, W w * U t w ∂P) = ∫ w, W w * U s w ∂P := by
  have hh : t ∈ Ico (0:ℝ) T := ⟨hs.trans hst,ht⟩
  have hk : s ∈ Ico (0:ℝ) T := ⟨hs,hst.trans_lt ht⟩
  have hv := truncation_limit hw hn (h.int _ hh) (h.nonneg _ hh)
  have hu := truncation_limit hw hn (h.int _ hk) (h.nonneg _ hk)
  have he : (∫⁻ w, ENNReal.ofReal (W w * U t w) ∂P) =
      ∫⁻ w, ENNReal.ofReal (W w * U s w) ∂P := by
    refine tendsto_nhds_unique hv (hu.congr' (.of_forall fun n => ?_))
    refine congrArg _ (h.law s t hs hst ht (fun w => min (n:ℝ) (W w)) ?_).symm
    refine ⟨Measurable.min measurable_const hw,n,ae_of_all _ fun w => ?_⟩
    rw [abs_of_nonneg (le_min (Nat.cast_nonneg _) (hn w))]
    exact min_le_left _ _
  have h₁ := ae_of_all P fun w => mul_nonneg (hn w) (h.nonneg _ hh w)
  have h₂ := ae_of_all P fun w => mul_nonneg (hn w) (h.nonneg _ hk w)
  have hj : Integrable (fun w => W w * U t w) P := by
    refine ⟨((hw.mono (ℱ.le _) le_rfl).mul ((h.read _ hh).mono (ℱ.le _) le_rfl)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h₁).mpr ?_⟩
    rw [he]
    exact (hasFiniteIntegral_iff_ofReal h₂).mp hi.hasFiniteIntegral
  exact ⟨hj,by rw [integral_eq_lintegral_of_nonneg_ae h₁ hj.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h₂ hi.aestronglyMeasurable,he]⟩

end Details

end Manuscript

#print axioms Manuscript.Details.truncation_limit
#print axioms Manuscript.Details.Fair.weighted

