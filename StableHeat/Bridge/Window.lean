import StableHeat.Bridge.Modular

/-! Predictable truncations with finite first moment and small modular error. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r : ℝ} {F G : Field Ω} {b : Prop} {N : Noise a P ℱ}


open Function
variable {D : Set Mark}
def withinBox (F : Field Ω) (D : Set Mark) : Field Ω :=
  fun w p => (Prod.snd ⁻¹' D).indicator (uncurry F) (w,p)

lemma Known.withinBox (h : Known ℱ F) (hD : MeasurableSet D) :
    Known ℱ (Poisson.withinBox F D) := by
  let _ := predict ℱ
  exact (show Measurable (uncurry F) from h).indicator (predict_mark ℱ hD)

lemma box_int [IsProbabilityMeasure P] (hm : Measurable (uncurry F)) (hd : Box a s t D)
    (hi : Integrable (fun q => toll (uncurry F q)) (P.prod (intensity a))) :
    Integrable (uncurry (withinBox F D)) (P.prod (intensity a)) := by
  let A := (Prod.snd ⁻¹' D : Set (Ω × Mark))
  have ha : MeasurableSet A := measurable_snd hd.measurable
  have : IsFiniteMeasure ((P.prod (intensity a)).restrict A) := by
    rw [isFiniteMeasure_restrict,show A = univ ×ˢ D by ext; simp [A],
      Measure.prod_prod,measure_univ,one_mul]
    exact hd.finite.ne
  suffices hh : IntegrableOn (uncurry F) A (P.prod (intensity a)) from
    (integrable_indicator_iff ha).mpr hh
  refine (hi.restrict.add (integrable_const 1)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs,toll,κ]
  linarith [exp_pos (-|uncurry F q|)]

lemma window_gap {M : Measure (Ω × Mark)} (a)
    (hm : Measurable (uncurry F)) (hi : Integrable (fun q => toll (uncurry F q)) M)
    (ht : ∀ ω p, p.1 ∉ Ioc s t → F ω p = 0) :
    Tendsto (fun n => gap M (uncurry F) (uncurry (withinBox F (window a s t n))))
      atTop (𝓝 0) := by
  have ht' : ∀ q : Ω × Mark, q.2.1 ∉ Ioc s t → toll (uncurry F q) = 0 :=
    fun q he => by simp [uncurry,ht _ _ he,toll]
  refine (window_dev a (toll_cont.measurable.comp hm) hi ht').congr fun n => ?_
  apply lintegral_congr
  intro q
  by_cases hq : q.2 ∈ window a s t n
  · simp [withinBox,uncurry,hq,toll]
  · simp only [withinBox,uncurry,mem_preimage,hq,not_false_eq_true,indicator_of_notMem,
      sub_zero,Function.comp_apply,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (toll_nn _)]

end StableHeat.Poisson

