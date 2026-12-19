import StableHeat.Approx.Raw
import StableHeat.Counting.Adapted

/-! Conditional compensation on elementary cells. All measurability
statements refer to the supplied filtration, even if it has extra randomness. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ} {D : Set Mark}
  {A : Set (Ω × Mark)} {H : Ω × Mark → ℝ≥0∞}

def sliceCount (N : Noise a P ℱ) (D : Set Mark) (A : Set (Ω × Mark)) (w : Ω) :=
  ((N.N w).restrict D) (Prod.mk w ⁻¹' A)

def CountLaw (N : Noise a P ℱ) (D : Set Mark) (A : Set (Ω × Mark)) :=
  AEMeasurable (sliceCount N D A) P ∧
  (∫⁻ w, sliceCount N D A w ∂P) = (P.prod ((intensity a).restrict D)) A

omit [IsProbabilityMeasure P] in
lemma mask_eval (hA : MeasurableSet A) (hD : MeasurableSet D) (w) (ν : Measure Mark) :
    (∫ p, mask D A w p ∂ν) = (ν.restrict D).real (Prod.mk w ⁻¹' A) := by
  have hm : MeasurableSet (Prod.mk w ⁻¹' A) := measurable_prodMk_left hA
  have he : mask D A w = ((Prod.mk w ⁻¹' A) ∩ D).indicator (fun _ => (1:ℝ)) := by
    rfl
  rw [he,integral_indicator (hm.inter hD),setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def,Measure.restrict_apply hm]

omit [IsProbabilityMeasure P] in
lemma Box.ae_finite (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) (hd : Box a s t D) :
    ∀ᵐ w ∂P, IsFiniteMeasure ((N.N w).restrict D) := by
  filter_upwards [Counting.count_finite N hs ht hd.measurable hd.finite hd.time] with w hw
  exact ⟨by simpa using hw⟩

theorem gate_compensation (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hd : Box a s t D) (hA : A ∈ gates ℱ) : CountLaw N D A := by
  let ν := (intensity a).restrict D
  let _ : IsFiniteMeasure ν := ⟨by simp [ν,hd.finite]⟩
  let Y := fun w : Ω => ν.real (Prod.mk w ⁻¹' A)
  have hi : Integrable Y P := by
    apply Integrable.of_bound
      (measurable_measure_prodMk_left (ν := ν) hA.1).ennreal_toReal.aestronglyMeasurable
      (ν.real univ)
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact measureReal_mono (subset_univ _)
  obtain ⟨X,V,h⟩ := (hA.2 a s t hs ht D hd).realize N
  have he : (fun w => ENNReal.ofReal ((X+Y) w)) =ᵐ[P] sliceCount N D A := by
    filter_upwards [h.ordinary,hd.ae_finite N hs ht] with w hw hf
    rw [Pi.add_apply,hw.2.2,mask_eval hA.1 hd.measurable,mask_eval hA.1 hd.measurable]
    unfold Y ν
    rw [sub_add_cancel,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  have hm : (0:Ω → ℝ) ≤ᵐ[P] X + Y := by
    filter_upwards [h.ordinary] with w hw
    simp only [Pi.add_apply,Pi.zero_apply,hw.2.2,mask_eval hA.1 hd.measurable,Y,ν,sub_add_cancel]
    exact measureReal_nonneg
  have hx := h.centered.1
  refine ⟨(hx.add hi).aemeasurable.ennreal_ofReal.congr he,?_⟩
  have hz : (∫ w, X w ∂P) = 0 := by simpa using h.centered.2 _ MeasurableSet.univ
  rw [← lintegral_congr_ae he,← ofReal_integral_eq_lintegral_ofReal (hx.add hi) hm,
    integral_add' hx hi,hz,zero_add,ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => measureReal_nonneg),Measure.prod_apply hA.1]
  exact lintegral_congr fun w => ENNReal.ofReal_toReal (measure_ne_top ν _)

end StableHeat.Poisson
