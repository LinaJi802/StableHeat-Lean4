import checks.RecordInput

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
variable [IsProbabilityMeasure P] {I : Type*} [MeasurableSpace I] {B : Ω → I}

theorem transfer_ae (hz : Measurable Z) (hb : Measurable B) {C : Record → Prop}
    (hc : ∀ᵐ R ∂P.map Z, C R) :
    ∀ᵐ i ∂P.map B, ∀ᵐ R ∂condDistrib Z B P i, C R := by
  apply Measure.ae_ae_of_ae_comp (κ := condDistrib Z B P)
  rw [condDistrib_comp_map hb.aemeasurable hz.aemeasurable]
  exact hc

theorem transfer_regular (hz : Measurable Z) (hb : Measurable B) (hr : j.Regular T (P.map Z)) :
    ∀ᵐ i ∂P.map B, j.Regular T (condDistrib Z B P i) := by
  have h := transfer_ae hz hb (Measure.ae_ae_of_ae_prod hr.represents)
  filter_upwards [transfer_ae hz hb hr.works,h] with i hw hi
  exact ⟨hw,(Measure.ae_prod_iff_ae_ae
    (mrepresents T (X := j.trace) j.trace_joint j.field_pred)).mpr hi⟩

def Respects (ℱ : Filtration ℝ m) (Z : Ω → Record) :=
  ∀ s ≥ 0, Measurable[ℱ s,history.rightCont s] Z

theorem respects_encode (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y) :
    Respects ℱ (encode N X Y) := by
  let _ := N.usual
  intro s hs D hD
  rw [← show ℱ.rightCont s = ℱ s from congrArg (fun f : Filtration ℝ m => f s)
    (Filtration.IsRightContinuous.eq (𝓕 := ℱ)),Filtration.rightCont_eq]
  rw [Filtration.rightCont_eq] at hD
  refine MeasurableSpace.measurableSet_iInf.mpr fun t =>
    MeasurableSpace.measurableSet_iInf.mpr fun ht => ?_
  obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp
    (show MeasurableSet[history t] D from MeasurableSpace.measurableSet_iInf.mp
      (MeasurableSpace.measurableSet_iInf.mp hD t) ht)
  exact past_encode N hx hy (hs.trans ht.le) hA

lemma pull_plan {F : Poisson.Field Record} (hz : Respects ℱ Z) (hs : 0 ≤ s)
    (hF : Plan a history.rightCont t s F) : Plan a ℱ t s (F ∘ Z) := by
  induction hF with
  | zero => exact .zero _
  | @branch r F G D _ hD _ _ ih ik =>
    classical
    convert Plan.branch _ (hz r hs hD) (ih hs) (ik hs) using 1
    ext w p
    by_cases he : Z w ∈ D <;> simp [he]
  | cons h₀ h₁ h₂ hf _ ih => exact .cons h₀ h₁ h₂ hf (ih (h₀.trans h₁))

end StableHeat.Restart

#print axioms StableHeat.Restart.transfer_regular
#print axioms StableHeat.Restart.respects_encode
#print axioms StableHeat.Restart.pull_plan

