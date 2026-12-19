import StableHeat.Factor.Scalar

/-! A conditional drift identity and its terminal value corrected for the remaining drift. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open scoped ENNReal NNReal
variable {a b c d s t r T L ε δ h x y z C D R : ℝ} {f g F G : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {B B' A A' V W : Ω × ℝ → ℝ} {U : ℝ → Ω → ℝ}


structure Driver (P : Measure Ω) (ℱ : Filtration ℝ m) (s t : ℝ)
    (U : ℝ → Ω → ℝ) (V W : Ω × ℝ → ℝ) : Prop where
  le : s ≤ t
  read : ∀ r ∈ Icc s t, Measurable[ℱ r] (U r)
  bound : ∃ C ≥ 0, ∀ r ∈ Icc s t, ∀ᵐ ω ∂P, |U r ω| ≤ C
  current : Measurable V
  rep : ∀ᵐ w ∂clock P s t, V w = U w.2 w.1
  force : Measurable W
  int : Integrable W (clock P s t)
  law : ∀ r ∈ Icc s t, ∀ E : Set Ω, MeasurableSet[ℱ r] E →
    Balance (P.restrict E) r t U W

def corrected (U : ℝ → Ω → ℝ) (W : Ω × ℝ → ℝ) (t : ℝ) (w : Ω × ℝ) :=
  U t w.1 - ∫ v in Ioc w.2 t, W (w.1,v)

omit [IsProbabilityMeasure P] in
lemma time_integral {S : Type*} [MeasurableSpace S] {F : S × ℝ → ℝ}
    {f g : S → ℝ} (h : Measurable F) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => ∫ r in Ioc (f x) (g x), F (x,r)) := by
  simp_rw [← integral_indicator measurableSet_Ioc]
  have hk : MeasurableSet {w : S × ℝ | w.2 ∈ Ioc (f w.1) (g w.1)} :=
    (measurableSet_lt (hf.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hg.comp measurable_fst))
  apply Heat.param_integral
  exact h.indicator hk

omit [IsProbabilityMeasure P] in
lemma clock_sub (P : Measure Ω) (a : s ≤ r) (b : t ≤ T) : clock P r t ≤ clock P s T :=
  Measure.prod_mono le_rfl (Measure.restrict_mono_set _ (Ioc_subset_Ioc a b))

namespace Driver

lemma endpoint (h : Driver P ℱ s t U V W) (hr : r ∈ Icc s t) : Integrable (U r) P := by
  obtain ⟨C,_,hc⟩ := h.bound
  exact .of_bound ((h.read _ hr).mono (ℱ.le _) le_rfl).aestronglyMeasurable C
    ((hc _ hr).mono fun _ hw => by rwa [Real.norm_eq_abs])

omit [IsProbabilityMeasure P] in
lemma measurable (h : Driver P ℱ s t U V W) : Measurable (corrected U W t) := by
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ => W (p.1.1,p.2)) :=
    h.force.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (((h.read t ⟨h.le,le_rfl⟩).mono (ℱ.le _) le_rfl).comp measurable_fst).sub
    (time_integral hm measurable_snd measurable_const)

lemma corrected_int (h : Driver P ℱ s t U V W) (hr : r ∈ Icc s t) :
    Integrable (fun ω => corrected U W t (ω,r)) P :=
  (h.endpoint ⟨h.le,le_rfl⟩).sub
    (h.int.mono_measure (clock_sub P hr.1 le_rfl)).integral_prod_left

lemma project (h : Driver P ℱ s t U V W) (hr : r ∈ Icc s t) :
    P[(fun ω => corrected U W t (ω,r)) | ℱ r] =ᵐ[P] U r := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _) (h.corrected_int hr)
    (fun _ _ _ => (h.endpoint hr).integrableOn) ?_ (h.read r hr).aestronglyMeasurable).symm
  intro E hE _
  have hh := h.law r hr E hE
  have hi : Integrable W ((P.restrict E).prod (volume.restrict (Ioc r t))) := hh.int
  have he := hh.value
  unfold clock at he
  rw [integral_prod _ hi] at he
  simp only [corrected]
  rw [integral_sub (h.endpoint ⟨h.le,le_rfl⟩).integrableOn hi.integral_prod_left,he,sub_sub_cancel]

lemma pay (h : Driver P ℱ s t U V W) (hr : r ∈ Icc s t) {D : Ω → ℝ}
    (hm : Measurable[ℱ r] D) (hi : Integrable (fun ω => D ω * corrected U W t (ω,r)) P) :
    (∫ ω, D ω * corrected U W t (ω,r) ∂P) = ∫ ω, D ω * U r ω ∂P := by
  rw [← integral_condExp (ℱ.le r)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hi
    (h.corrected_int hr),h.project hr] with ω hw he
  exact hw.trans (congrArg (D ω * ·) he)

lemma inner (h : Driver P ℱ s t U V W) (hm : ∀ r ∈ Icc s t, Measurable[ℱ r] (fun ω => B (ω,r)))
    (hi : Integrable (B * corrected U W t) (clock P s t))
    (hj : Integrable (B * V) (clock P s t)) :
    (∫ w, (B * corrected U W t) w ∂clock P s t) = ∫ w, (B * V) w ∂clock P s t := by
  have hr : ∀ᵐ r ∂volume.restrict (Ioc s t), ∀ᵐ ω ∂P, V (ω,r) = U r ω := by
    apply Measure.ae_ae_of_ae_prod (p := fun w : ℝ × Ω => V (w.2,w.1) = U w.1 w.2)
    exact (Measure.measurePreserving_swap (μ := volume.restrict (Ioc s t))
      (ν := P)).quasiMeasurePreserving.ae h.rep
  unfold clock at hi hj ⊢
  rw [integral_prod_symm _ hi,integral_prod_symm _ hj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hr,hi.prod_left_ae] with r h₁ h₂ h₃
  refine (h.pay (Ioc_subset_Icc_self h₁) (hm _ (Ioc_subset_Icc_self h₁)) h₃).trans ?_
  exact integral_congr_ae (h₂.mono fun ω he => congrArg (B (ω,r) * ·) he.symm)

end Driver
end StableHeat.Growth
