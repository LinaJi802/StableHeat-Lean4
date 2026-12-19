import StableHeat.Compensation.Events

/-! Predictable compensation for nonnegative integrands on a finite-intensity window. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ} {D : Set Mark}
  {A : Set (Ω × Mark)} {H : Ω × Mark → ℝ≥0∞}

def rawWindow (N : Noise a P ℱ) (D : Set Mark) (H : Ω × Mark → ℝ≥0∞) (w : Ω) :=
  ∫⁻ p in D, H (w,p) ∂N.N w

theorem window_compensation (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hd : Box a s t D) (h : Measurable[predict ℱ] H) :
    AEMeasurable (rawWindow N D H) P ∧
    (∫⁻ w, rawWindow N D H w ∂P) = ∫⁻ q, H q ∂P.prod ((intensity a).restrict D) := by
  refine @Measurable.ennreal_induction _ (predict ℱ) (fun F => AEMeasurable (rawWindow N D F) P ∧
    (∫⁻ w, rawWindow N D F w ∂P) = ∫⁻ q, F q ∂P.prod ((intensity a).restrict D)) ?_ ?_ ?_ H h
  · intro c A hA
    have hm := predict_le ℱ A hA
    have he : rawWindow N D (A.indicator fun _ => c) = fun w => c*sliceCount N D A w := by
      ext w
      exact lintegral_indicator_const (measurable_prodMk_left hm) c
    have hu := event_compensation N hs ht hd hA
    rw [he,lintegral_const_mul'' c hu.1,hu.2,lintegral_indicator_const hm]
    exact ⟨aemeasurable_const.mul hu.1,rfl⟩
  · intro F G _ hf _ ih ik
    have hm := hf.mono (predict_le ℱ) le_rfl
    have he : rawWindow N D (F+G) = fun w => rawWindow N D F w + rawWindow N D G w := by
      ext w
      exact lintegral_add_left (hm.comp measurable_prodMk_left) _
    rw [he,lintegral_add_left' ih.1,ih.2,ik.2]
    exact ⟨ih.1.add ik.1,(lintegral_add_left hm G).symm⟩
  · intro F hf hu ih
    have hm (n) := (hf n).mono (predict_le ℱ) le_rfl
    have he : rawWindow N D (fun q => ⨆ n, F n q) = fun w => ⨆ n, rawWindow N D (F n) w := by
      ext w
      exact lintegral_iSup (f := fun n p => F n (w,p)) (fun n =>
        (hm n).comp measurable_prodMk_left) (fun _ _ h p => hu h _)
    have hk (w) : Monotone (fun n => rawWindow N D (F n) w) :=
      fun _ _ h => lintegral_mono fun _ => hu h _
    rw [he,lintegral_iSup' (fun n => (ih n).1) (ae_of_all _ hk),lintegral_iSup hm hu]
    exact ⟨AEMeasurable.iSup (fun n => (ih n).1),iSup_congr fun n => (ih n).2⟩

end StableHeat.Poisson
