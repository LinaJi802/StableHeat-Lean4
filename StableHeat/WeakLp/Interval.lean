import StableHeat.Integrals.Existence
import StableHeat.Paper.Interval

/-! Increments of a predictable field with finite expected modular. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}

def segmentField (F : Field Ω) (s t : ℝ) (w : Ω) (p : Mark) :=
  if p.1 ∈ Ioc s t then F w p else 0

omit m in
lemma segment_join (F : Field Ω) (hs : 0 ≤ s) (ht : s ≤ t) (w p) :
    segmentField F 0 s w p + segmentField F s t w p = segmentField F 0 t w p := by
  unfold segmentField
  simp only [mem_Ioc]
  split_ifs <;> grind

omit m in
lemma segment_iterate (F : Field Ω) (hs : 0 ≤ s) (ht : t ≤ T) :
    segmentField (segmentField F 0 T) s t = segmentField F s t := by
  ext w p
  by_cases h : p.1 ∈ Ioc s t
  · have hu : p.1 ∈ Ioc 0 T := ⟨hs.trans_lt h.1,h.2.trans ht⟩
    simp [segmentField,h,hu]
  simp [segmentField,h]

omit m in
lemma segment_full (hs : ∀ w p, p.1 ∉ Ioc 0 T → F w p = 0) (ht : T ≤ t) :
    segmentField F 0 t = F := by
  ext w p
  by_cases h : p.1 ∈ Ioc 0 t
  · simp [segmentField,h]
  · rw [segmentField,ite_eq_right h,hs w p (fun he => h ⟨he.1,he.2.trans ht⟩)]

lemma Known.segment (h : Known ℱ F) (s t) : Known ℱ (segmentField F s t) := by
  let _ := predict ℱ
  exact Measurable.ite ((predict_mark ℱ).fst measurableSet_Ioc)
    (show Measurable (uncurry F) from h) measurable_const

structure FiniteCost (P : Measure Ω) (a : ℝ) (ℱ : Filtration ℝ m) (F : Field Ω) : Prop where
  known : Known ℱ F
  finite : Integrable (fun q => toll (uncurry F q)) (P.prod (intensity a))

namespace FiniteCost
variable (h : FiniteCost P a ℱ F)
include h

omit [IsProbabilityMeasure P] in
lemma segment (s t) : FiniteCost P a ℱ (segmentField F s t) := by
  have hm := h.known.segment s t
  refine ⟨hm,h.finite.mono' (toll_cont.measurable.comp hm.meas).aestronglyMeasurable ?_⟩
  filter_upwards with q
  rw [Real.norm_eq_abs,abs_of_nonneg (toll_nn _)]
  simp only [uncurry,segmentField]
  split
  · exact le_rfl
  · simpa [toll] using toll_nn (F q.1 q.2)

lemma integral_iff {X : Ω → ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ProbIntegral N s t (segmentField F s t) X ↔ IsIntegral N False s t (segmentField F s t) X := by
  have k := h.segment s t
  exact probIntegral_iff hs ht k.known k.finite (fun _ _ hp => ite_eq_right hp)
    (fun e => e.elim)

lemma increment (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t) :
    ∃ X, IsIntegral N False s t (segmentField F s t) X := by
  have k := h.segment s t
  obtain ⟨X,hx,_⟩ := k.known.compensated N hs ht (k.finite.prod_right_ae.mono (fun w hw =>
    (smallLarge_int (k.known.meas.comp measurable_prodMk_left)).mpr hw)) (fun _ _ hp => ite_eq_right hp)
  exact ⟨X,(h.integral_iff hs ht).mp hx⟩

lemma conditional (hx : IsIntegral N False 0 s (segmentField F 0 s) X)
    (hy : IsIntegral N False 0 t (segmentField F 0 t) Y) (hs : 0 ≤ s) (ht : s ≤ t) :
    X =ᵐ[P] P[Y | ℱ s] := by
  obtain ⟨Z,hz⟩ := h.increment N hs ht
  have he := hy.unique (hx.join hz le_rfl hs ht)
    (ae_of_all _ fun q => (segment_join F hs ht _ _).symm)
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hy.centered.1
    (fun _ _ _ => hx.centered.1.integrableOn) _ (hx.adapted hs).1.aestronglyMeasurable
  intro A hA _
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_add hx.centered.1.integrableOn
    hz.centered.1.integrableOn,hz.centered.2 _ hA,add_zero]

end FiniteCost
end StableHeat.Poisson
