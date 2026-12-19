import StableHeat.Factor.Product

/-! Time primitives of predictable rates are adapted. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open MeasurableSpace
open scoped ENNReal NNReal
variable {a b c d s t r T L ε δ h x y z C D R : ℝ} {f g F G : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {B B' A A' V W : Ω × ℝ → ℝ} {U : ℝ → Ω → ℝ}


def Past (ℱ : Filtration ℝ m) (J : Ω × ℝ → ℝ) :=
  Measurable[pred ℱ] (fun w : ℝ × Ω => J (w.2,w.1))

def accumulated (s : ℝ) (J : Ω × ℝ → ℝ) (w : Ω × ℝ) := ∫ r in Ioc s w.2, J (w.1,r)

lemma past_time (ℱ : Filtration ℝ m) : Measurable[pred ℱ] (Prod.fst : ℝ × Ω → ℝ) :=
  measurable_of_Ioi fun r => measurableSet_generateFrom ⟨r,univ,MeasurableSet.univ,by ext; simp⟩

lemma cut_meas (ℱ : Filtration ℝ m) (t : ℝ) :
    @Measurable (Ω × ℝ) (ℝ × Ω) ((ℱ t).prod inferInstance) (pred ℱ)
      (fun w => (min w.2 t,w.1)) := by
  let _ : MeasurableSpace Ω := ℱ t
  refine measurable_generateFrom ?_
  rintro _ ⟨s,A,hA,rfl⟩
  by_cases hs : s < t
  · rw [show (fun w : Ω × ℝ => (min w.2 t,w.1)) ⁻¹' (Ioi s ×ˢ A) = A ×ˢ Ioi s by
      ext; simp [lt_min_iff,hs,and_comm]]
    exact (ℱ.mono hs.le _ hA).prod measurableSet_Ioi
  · rw [show (fun w : Ω × ℝ => (min w.2 t,w.1)) ⁻¹' (Ioi s ×ˢ A) = ∅ by
      ext; simp [lt_min_iff,hs]]
    exact MeasurableSet.empty

omit [IsProbabilityMeasure P] in
lemma accumulated_meas (h : Measurable A) (s) : Measurable (accumulated s A) :=
  time_integral (h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    measurable_const measurable_snd

namespace Past

lemma meas (h : Past ℱ A) : Measurable A :=
  (Measurable.mono h (pred_le ℱ) le_rfl).comp measurable_swap

lemma read (h : Past ℱ A) (r) : Measurable[ℱ r] (fun ω => A (ω,r)) := by
  unfold Past at h
  have he := h.comp (cut_meas ℱ r)
  let _ : MeasurableSpace Ω := ℱ r
  simpa [Function.comp_def] using he.comp (measurable_id'.prodMk (measurable_const (a := r)))

lemma integral (h : Past ℱ A) (s r) :
    Measurable[ℱ r] (fun ω => accumulated s A (ω,r)) := by
  unfold Past at h
  have h₁ := h.comp (cut_meas ℱ r)
  let _ : MeasurableSpace Ω := ℱ r
  have he : Measurable (fun p : Ω × ℝ => A (p.1,min p.2 r)) := h₁
  have hf := he.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc s r))
  unfold accumulated
  rw [show (fun ω => ∫ v in Ioc s r, A (ω,v)) =
    fun ω => ∫ v in Ioc s r, A (ω,min v r) by
      funext ω
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      simp only [min_eq_left hv.2]]
  exact hf.measurable

lemma time (ℱ : Filtration ℝ m) (h : Measurable f) : Past ℱ (fun w => f w.2) :=
  h.comp (past_time ℱ)

end Past

structure Meter (P : Measure Ω) (ℱ : Filtration ℝ m) (s t : ℝ) (J : Ω × ℝ → ℝ) : Prop where
  le : s ≤ t
  past : Past ℱ J
  nn : 0 ≤ᵐ[clock P s t] J
  int : Integrable J (clock P s t)

namespace Meter

omit [IsProbabilityMeasure P] in
lemma restrict (h : Meter P ℱ s t A) (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    Meter P ℱ a b A :=
  ⟨hab,h.past,ae_mono (clock_sub _ ha hb) h.nn,h.int.mono_measure (clock_sub _ ha hb)⟩

lemma paths (h : Meter P ℱ s t A) :
    ∀ᵐ ω ∂P, Scalar s t (fun r => accumulated s A (ω,r)) (fun r => A (ω,r)) ∧
      (∀ r ∈ Icc s t, 0 ≤ accumulated s A (ω,r)) ∧
      (∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ A (ω,r)) := by
  filter_upwards [h.int.prod_right_ae,Measure.ae_ae_of_ae_prod h.nn] with ω hi hn
  exact ⟨Scalar.primitive hi h.le,fun r hr => integral_nonneg_of_ae
    (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hr.2)) hn),hn⟩

lemma fixed (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ m)
    (hst : s ≤ t) (hf : Measurable f) (hn : ∀ r ∈ Ioc s t, 0 ≤ f r)
    (hi : IntegrableOn f (Ioc s t)) : Meter P ℱ s t (fun w => f w.2) :=
  ⟨hst,Past.time ℱ hf,(clock_time P s t).mono fun _ hw => hn _ hw,hi.comp_snd _⟩

end Meter
end StableHeat.Growth
