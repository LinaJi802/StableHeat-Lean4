import StableHeat.Poisson.Integral

/-! Terminal measurability and integrability of the action. -/
noncomputable section
namespace StableHeat.Poisson
open Set MeasureTheory Filter Real Topology
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ}
  {F : Field Ω} {X V : Ω → ℝ} {positive : Prop}

lemma measurable_ae [ℱ.IsComplete P] {Y : Ω → ℝ} (h : X =ᵐ[P] Y) (hm : Measurable[ℱ t] Y) :
    Measurable[ℱ t] X := by
  intro A hA
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hA) ?_
  filter_upwards [h] with ω hw
  exact show X ω ∈ A ↔ Y ω ∈ A by rw [hw]

lemma measurable_lim [ℱ.IsComplete P] {Y : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable[ℱ t] (Y n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) : Measurable[ℱ t] X :=
  measurable_ae (P := P) (h.mono fun _ hw => hw.liminf_eq.symm) (Measurable.liminf hm)

lemma Elementary.adapted (h : Elementary N positive t s F X V) (hst : s ≤ t) :
    Measurable[ℱ t] X ∧ Measurable[ℱ t] V := by
  induction h with
  | zero => exact ⟨measurable_const,measurable_const⟩
  | branch _ hB _ _ ih ik =>
    exact ⟨(ih hst).1.piecewise (ℱ.mono hst _ hB) (ik hst).1,
      (ih hst).2.piecewise (ℱ.mono hst _ hB) (ik hst).2⟩
  | cons hs hsr hrt hf _ _ ih =>
    exact ⟨((N.step_meas hs hsr hf).mono (ℱ.mono hrt) le_rfl).add (ih hrt).1,
      measurable_const.add (ih hrt).2⟩

variable [IsProbabilityMeasure P]

theorem IsIntegral.adapted (h : IsIntegral N positive s t F X) (hst : s ≤ t) :
    Measurable[ℱ t] X ∧ Measurable[ℱ t] (fun ω => action (intensity a) (F ω)) := by
  obtain ⟨h⟩ := h
  let _ := N.complete
  exact ⟨measurable_lim (Y := h.Y) (fun n => ((h.simple n).adapted hst).1) h.limit,
    measurable_lim (Y := h.V) (fun n => ((h.simple n).adapted hst).2) h.cost_limit⟩

theorem IsIntegral.cost (h : IsIntegral N positive s t F X) :
    ∀ᵐ ω ∂P, Integrable (fun p => κ |F ω p|) (intensity a) := by
  obtain ⟨h⟩ := h
  obtain ⟨B,hB,hb⟩ := h.fieldDom
  filter_upwards [hB.prod_right_ae,Measure.ae_ae_of_ae_prod h.fieldLimit,
    Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hb)] with ω hi hp hd
  have hlim : ∀ᵐ p ∂intensity a, Tendsto (fun n => κ |h.H n ω p|) atTop (𝓝 (κ |F ω p|)) := by
    filter_upwards [hp] with p hl
    exact (show Continuous (fun z : ℝ => κ |z|) by unfold κ; fun_prop).continuousAt.tendsto.comp hl
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n =>
    ((h.simple n).properties ω).2.2.1.aestronglyMeasurable) hlim,
    hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral ?_ hlim⟩
  exact fun n => hd.mono fun p hh => by
    rw [Real.norm_eq_abs,abs_of_nonneg (κ_nn _)]
    exact hh n

end StableHeat.Poisson
