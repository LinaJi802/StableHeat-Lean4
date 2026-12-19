import StableHeat.Paper.Modular

/-! The compensated integral as a limit in probability. No sign constraint or L¹ hypothesis on the output. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r ε : ℝ} {F G H : Field Ω} {b : Prop} {N : Noise a P ℱ}
  {X Y V W : Ω → ℝ} {Z U : ℕ → Ω → ℝ} {D E : ℕ → Field Ω}


/-- An ordinary integral on each side for an elementary predictable integrand. -/
def payment (N : Noise a P ℱ) (F : Field Ω) (w : Ω) :=
  (∫ p, F w p ∂N.N w) - ∫ p, F w p ∂intensity a

def discrepancy (a : ℝ) (F G : Field Ω) (w : Ω) :=
  ∫ p, smallLarge (F w p - G w p) ∂intensity a

/-- The local compensated Poisson integral on (s,t]. Both limits are in probability.
The topology of integrands uses the pathwise integral of min(|x|²,|x|). -/
def ProbIntegral (N : Noise a P ℱ) (s t : ℝ) (F : Field Ω) (X : Ω → ℝ) : Prop :=
  Measurable (uncurry F) ∧
  (∀ᵐ w ∂P, Integrable (fun p => smallLarge (F w p)) (intensity a)) ∧
  ∃ D : ℕ → Field Ω, (∀ n, Plan a ℱ t s (D n)) ∧
    TendstoInMeasure P (fun n => discrepancy a (D n) F) atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun n => payment N (D n)) atTop X

/-- Equivalent subsequence formulation of the local integral. -/
structure LocalIntegral (N : Noise a P ℱ) (s t : ℝ) (F : Field Ω) (X : Ω → ℝ) : Prop where
  field : FiniteAction P a F
  approx : ∃ (D : ℕ → Field Ω) (Z U : ℕ → Ω → ℝ), (∀ n : ℕ, Elementary N False t s (D n) (Z n) (U n)) ∧
    (∀ᵐ w ∂P, Tendsto (fun n => charge a (D n) F w) atTop (𝓝 0)) ∧
    ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (X w))

lemma FiniteAction.bounds (h : FiniteAction P a F) (k : FiniteAction P a G) :
    ∀ᵐ w ∂P, charge a F G w ≤ discrepancy a F G w ∧
      discrepancy a F G w ≤ 4*charge a F G w := by
  have d := h.diff k
  filter_upwards [d.finite] with w hi
  have hj := (smallLarge_int (μ := intensity a) (d.at_mark w)).mpr hi
  refine ⟨integral_mono hi hj (fun _ => toll_smallLarge _),?_⟩
  unfold charge
  rw [← integral_const_mul]
  exact integral_mono hj (hi.const_mul _) (fun _ => smallLarge_toll _)

lemma Elementary.payment_eq (h : Elementary N b t s F X V) : X =ᵐ[P] payment N F :=
  h.ordinary.mono fun _ he => he.2.2

lemma ProbIntegral.toLocal (h : ProbIntegral N s t F X) : LocalIntegral N s t F X := by
  obtain ⟨hm,hi,D,hD,hd,hx⟩ := h
  have hf : FiniteAction P a F := ⟨hm,hi.mono fun w hw =>
    (smallLarge_int (f := F w) (hm.comp measurable_prodMk_left)).mp hw⟩
  choose Z U hz using fun n => (hD n).realize N
  obtain ⟨u,hu,he⟩ := hd.exists_seq_tendsto_ae
  obtain ⟨v,hv,hv'⟩ := (hx.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  let k := u ∘ v
  refine ⟨hf,D ∘ k,Z ∘ k,U ∘ k,fun _ => hz _,?_,?_⟩
  · filter_upwards [he,ae_all_iff.mpr (fun n => (hz n).finiteAction.bounds hf)] with w hw hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hw.comp hv.tendsto_atTop) (fun _ => charge_nn _ _ _ _) (fun _ => (hb _).1)
  · filter_upwards [hv',ae_all_iff.mpr (fun n => (hz n).payment_eq)] with w hw hb
    exact hw.congr' (Eventually.of_forall fun n => (hb _).symm)

lemma LocalIntegral.adapted (h : LocalIntegral N s t F X) (ht : s ≤ t) :
    Measurable[ℱ t] X := by
  let _ := N.complete
  obtain ⟨D,Z,U,hz,_,hl⟩ := h.approx
  exact measurable_lim (Y := Z) (P := P) (fun n => ((hz n).adapted ht).1) hl

variable [IsProbabilityMeasure P]

lemma LocalIntegral.prob (h : LocalIntegral N s t F X) (ht : s ≤ t) :
    ProbIntegral N s t F X := by
  obtain ⟨D,Z,U,hz,hd,hl⟩ := h.approx
  refine ⟨h.field.meas,h.field.finite.mono fun w hw =>
    (smallLarge_int (h.field.at_mark w)).mpr hw,D,fun n => (hz n).plan,?_,?_⟩
  · have hm (n) : Measurable (discrepancy a (D n) F) :=
      Heat.param_integral (smallLarge_cont.measurable.comp ((hz n).plan.measurable.sub h.field.meas))
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
    filter_upwards [hd,ae_all_iff.mpr (fun n => (hz n).finiteAction.bounds h.field)] with w hw hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hw _ (fun n => (hb n).1) (fun n => (hb n).2)
    simpa using hw.const_mul 4
  · exact (tendstoInMeasure_of_tendsto_ae
      (fun n => (((hz n).adapted ht).1.mono (ℱ.le _) le_rfl).aestronglyMeasurable)
      hl).congr_left (fun n => (hz n).payment_eq)

lemma IsIntegral.localIntegral (h : IsIntegral N b s t F X) (hm : Measurable (uncurry F)) :
    LocalIntegral N s t F X := by
  have hf := h.cost
  obtain ⟨e⟩ := h
  refine ⟨⟨hm,hf⟩,e.H,e.Y,e.V,fun n => (e.simple n).weaken (fun d => d.elim),?_,e.limit⟩
  obtain ⟨B,hB,hb⟩ := e.fieldDom
  filter_upwards [hB.prod_right_ae,Measure.ae_ae_of_ae_prod e.fieldLimit,
    Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hb),hf] with w hi hp hd hw
  have hu := toll_convergence (u := fun n => e.H n w) (f := F w)
    (fun n => (e.simple n).finiteAction.at_mark _) hi
    (fun n => hd.mono fun _ hj => hj n) hp (g := F w)
    (hm.comp measurable_prodMk_left) hw
  simpa only [charge,sub_self,toll,abs_zero,κ_zero,integral_zero] using hu

end StableHeat.Poisson

