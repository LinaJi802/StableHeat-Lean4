import StableHeat.Approx.Ring

/-! Approximation on each finite mark window. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}

open MeasurableSpace Function
lemma predict_le (ℱ : Filtration ℝ m) : predict ℱ ≤ inferInstanceAs (MeasurableSpace (Ω × Mark)) :=
  generateFrom_le fun _ h => h.1

lemma Known.meas (h : Known ℱ F) : Measurable (uncurry F) :=
  Measurable.mono h (predict_le ℱ) le_rfl

lemma predict_mark (ℱ : Filtration ℝ m) : Measurable[predict ℱ] (Prod.snd : Ω × Mark → Mark) :=
  fun _ h => measurableSet_generateFrom (mark_gate _ h)

lemma predict_time (ℱ : Filtration ℝ m) :
    Measurable[predict ℱ,SPDE.pred ℱ] (fun q : Ω × Mark => (q.2.1,q.1)) := by
  let _ := predict ℱ
  refine measurable_generateFrom ?_
  rintro _ ⟨r,A,hA,rfl⟩
  exact measurableSet_generateFrom (time_gate hA)

lemma predict_field {u : SPDE.Density Ω} (h : SPDE.Predictable ℱ u) :
    Measurable[predict ℱ] (fun q : Ω × Mark => u q.2.1 q.1 q.2.2.1) := by
  let _ := predict ℱ
  let _ := SPDE.pred ℱ
  exact Measurable.comp h ((predict_time ℱ).prodMk (predict_mark ℱ).snd.fst)

lemma gates_univ (ℱ : Filtration ℝ m) : univ ∈ gates ℱ := by
  simpa using mark_gate ℱ (MeasurableSet.univ (α := Mark))

variable {D : Set Mark} {ε : ℝ≥0∞}
lemma plan_lin (hs : 0 ≤ s) (ht : s ≤ t) (hd : Box a s t D)
    {g : Ω × Mark → ℝ} (h : Lin (gates ℱ) g) :
    Plan a ℱ t s (fun ω p => D.indicator (fun p => g (ω,p)) p) := by
  classical
  induction h with
  | @cell c A hA =>
    convert (hA.2 a s t hs ht D hd).comp (g := fun x => x*c) (by fun_prop) (zero_mul c) using 1
    ext ω p
    by_cases hp : p ∈ D <;> by_cases hw : (ω,p) ∈ A <;> simp [mask,hp,hw]
  | add _ _ ih ik =>
    convert ih.add ik using 1
    ext ω p
    by_cases hp : p ∈ D <;> simp [hp]

lemma dense_restrict (M : Measure (Ω × Mark)) [IsFiniteMeasure M] (hm : Known ℱ F)
    (hi : Integrable (uncurry F) M) (he : 0 < ε) :
    ∃ g, Lin (gates ℱ) g ∧ dev M (uncurry F) g < ε := by
  have hi' := Integrable.trim (predict_le ℱ) hi (Measurable.stronglyMeasurable hm)
  obtain ⟨g,hg,hg'⟩ := dense_ring (m := predict ℱ) (μ := M.trim (predict_le ℱ)) (gate_ring ℱ) (gates_univ ℱ) rfl hm hi' he
  refine ⟨g,hg,?_⟩
  have h₁ : Measurable[predict ℱ] g := hg.meas (m := predict ℱ) rfl
  have h₂ : Measurable[predict ℱ] (fun x => ‖uncurry F x-g x‖ₑ) := by
    let _ := predict ℱ
    exact ((show Measurable (uncurry F) from hm).sub h₁).eNorm
  exact (lintegral_trim (predict_le ℱ) h₂).symm.trans_lt hg'

lemma Known.box (h : Known ℱ F) (hs : 0 ≤ s) (ht : s ≤ t) (hd : Box a s t D)
    [IsProbabilityMeasure P] (hi : Integrable (uncurry F) (P.prod (intensity a))) (he : 0 < ε) :
    ∃ G, Plan a ℱ t s G ∧
      dev (P.prod (intensity a)) ((Prod.snd ⁻¹' D).indicator (uncurry F)) (uncurry G) < ε := by
  classical
  let A : Set (Ω × Mark) := Prod.snd ⁻¹' D
  have hA : MeasurableSet A := measurable_snd hd.measurable
  have : IsFiniteMeasure ((P.prod (intensity a)).restrict A) := by
    rw [isFiniteMeasure_restrict]
    rw [show A = univ ×ˢ D by ext; simp [A],Measure.prod_prod,measure_univ,one_mul]
    exact hd.finite.ne
  obtain ⟨g,hg,hg'⟩ := dense_restrict ((P.prod (intensity a)).restrict A)
    h hi.integrableOn he
  refine ⟨_,plan_lin hs ht hd hg,?_⟩
  unfold dev at *
  rw [← lintegral_indicator hA] at hg'
  refine lt_of_eq_of_lt (lintegral_congr fun q => ?_) hg'
  by_cases hq : q.2 ∈ D <;> simp [uncurry,A,hq]

end StableHeat.Poisson
