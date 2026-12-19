import StableHeat.Shift.Tests

/-! Full conditional law of the future noise, jointly with any measurable record of the past. -/
noncomputable section
namespace StableHeat.Cloud
open Real Set MeasureTheory Filter Topology Function Poisson
open scoped ENNReal
variable {a s t r : ℝ} {A : Set World} {f g : Mark → ℝ} {F G : World → ℝ} {ω : World} {p : Mark}


lemma future_cond (ht : 0 ≤ t) (hA : MeasurableSet[flow a t] A) :
    ((base a).restrict A).map (future a t) = base a A • base a := by
  have : IsFiniteMeasure (base a A • base a) :=
    Measure.smul_finite _ (measure_ne_top (base a) A)
  refine reads_ext (a := a) ht ?_
  intro F h
  obtain ⟨f,hf,h₁,h₂⟩ := h.linear
  rw [integral_map (mfuture _ _).aemeasurable h.meas.aestronglyMeasurable,
    integral_congr_ae (ae_restrict_of_ae h₂),integral_smul_measure,smul_eq_mul,
    integral_congr_ae h₁,after_law hf ht hA]
  rfl

lemma future_preserves (a) (ht : 0 ≤ t) : MeasurePreserving (future a t) (base a) (base a) :=
  ⟨mfuture _ _,by simpa using future_cond (a := a) ht MeasurableSet.univ⟩

variable {E : Type*} [MeasurableSpace E] {X : World → E} {φ : E → World → ℝ}
  {ψ : E → World → ℝ≥0∞}

lemma future_joint (ht : 0 ≤ t) (hm : Measurable[flow a t] X) :
    MeasurePreserving (fun ω => (X ω,future a t ω)) (base a) (((base a).map X).prod (base a)) := by
  have h := hm.mono ((flow a).le _) le_rfl
  have hl := h.prodMk (mfuture a t)
  refine ⟨hl,(Measure.prod_eq ?_).symm⟩
  intro U V hU hV
  rw [Measure.map_apply hl (hU.prod hV),Measure.map_apply h hU]
  have he := congrArg (fun ν : Measure World => ν V) (future_cond ht (hm hU))
  change ((base a).restrict (X ⁻¹' U)).map (future a t) V = (base a (X ⁻¹' U) • base a) V at he
  rw [Measure.map_apply (mfuture _ _) hV,Measure.restrict_apply ((mfuture _ _) hV),
    _root_.smul_apply,smul_eq_mul,inter_comm] at he
  exact he

lemma future_lintegral (ht : 0 ≤ t) (hm : Measurable[flow a t] X)
    (hf : Measurable (uncurry ψ)) :
    (∫⁻ ω, ψ (X ω) (future a t ω) ∂base a) =
      ∫⁻ ω, ∫⁻ w, ψ (X ω) w ∂base a ∂base a := by
  have hi := future_joint ht hm
  have hu := hm.mono ((flow a).le _) le_rfl
  have he : Measurable (fun x => ∫⁻ w, ψ x w ∂base a) := hf.lintegral_prod_right'
  rw [← lintegral_map he hu]
  exact (hi.lintegral_comp hf).trans (by rw [lintegral_prod _ hf.aemeasurable]; rfl)

lemma future_ae {p : E → World → Prop} (ht : 0 ≤ t) (hm : Measurable[flow a t] X)
    (hf : MeasurableSet {z : E × World | p z.1 z.2})
    (h : ∀ᵐ ω ∂base a, ∀ᵐ w ∂base a, p (X ω) w) :
    ∀ᵐ ω ∂base a, p (X ω) (future a t ω) := by
  have hi := future_joint ht hm
  refine hi.quasiMeasurePreserving.ae (p := fun z => p z.1 z.2) ?_
  have hu : MeasurePreserving X (base a) ((base a).map X) :=
    ⟨hm.mono ((flow a).le _) le_rfl,rfl⟩
  have hv := hu.prod (MeasurePreserving.id (base a))
  rw [← hv.map_eq,ae_map_iff hv.measurable.aemeasurable hf]
  exact (Measure.ae_prod_iff_ae_ae (hv.measurable hf)).mpr h

lemma future_integral (ht : 0 ≤ t) (hm : Measurable[flow a t] X)
    (hf : Measurable (uncurry φ))
    (hi : Integrable (fun ω => φ (X ω) (future a t ω)) (base a)) :
    (∫ ω, φ (X ω) (future a t ω) ∂base a) =
      ∫ ω, ∫ w, φ (X ω) w ∂base a ∂base a := by
  have hu := hm.mono ((flow a).le _) le_rfl
  have hv := future_joint ht hm
  have hj := (hv.integrable_comp hf.aestronglyMeasurable).mp hi
  have he : Measurable (fun x => ∫ w, φ x w ∂base a) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  rw [← integral_map hu.aemeasurable he.aestronglyMeasurable]
  exact (integral_map hv.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [hv.map_eq,integral_prod _ hj]; rfl)

end StableHeat.Cloud
