import checks.RecursiveCutoff

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Cutoff Details.FindMark
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {a d : ℝ} {μ η : State} {F : Set Mark}


open HalfLine
lemma record_equation (N : HalfLine.Rain a P 𝓕) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (hf : MeasurableSet F) (hF : intensity a F < ∞) (μ : State) :
    Statement.CutEquation N μ d ((recordBuild a hf).process N.N μ d)
      ((recordBuild a hf).field N.N μ d) := by
  have h := equation_by_counts N.extend ha hd hf hF μ
  refine ⟨⟨fun t => ?_,?_,h.initial,fun _ => h.nonneg _,record_predictable N μ d hf,?_⟩,?_⟩
  · have he := h.adapted t t.coe_nonneg
    rw [extend_apply,Real.toNNReal_coe] at he
    exact he
  · filter_upwards [h.cadlag] with w hw
    simpa using! cadlag_down hw
  · have he : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h.represents,he] with p hp ht
    unfold Construction.process Construction.field
    rw [Real.coe_toNNReal _ ht.le]
    exact hp
  intro φ hφ
  obtain ⟨I,hc,hi,he⟩ := h.weak hφ
  refine ⟨fun t => I t,?_,?_,?_⟩
  · filter_upwards [hc] with w hw
    simpa using! cadlag_down hw
  · intro t
    rw [record_input,compensated_iff]
    exact hi _ t.coe_nonneg
  · filter_upwards [he] with w hw t
    change SPDE.eval (countPath N.extend F μ d t w) φ = SPDE.eval μ φ + 1/2 *
      (∫ s in Ioc (0:ℝ) (t:ℝ), SPDE.eval (countPath N.extend F μ d s.toNNReal w)
        (deriv (deriv φ))) + I t w
    rw [restrict_test]
    exact hw t t.coe_nonneg

lemma record_order (N : HalfLine.Rain a P 𝓕) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (hf : MeasurableSet F) (hF : intensity a F < ∞)
    (ho : (μ : Measure ℝ) ≤ η) :
    ∀ᵐ w ∂P, ∀ t, ((recordBuild a hf).process N.N μ d t w : Measure ℝ) ≤
      (recordBuild a hf).process N.N η d t w :=
  (count_order N.extend ha hd hf hF ho).mono fun _ h t => h t t.coe_nonneg

end Manuscript

#print axioms Manuscript.record_equation
#print axioms Manuscript.record_order

