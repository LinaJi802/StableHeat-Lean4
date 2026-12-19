import checks.PriceFormula

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


/-- Dynkin's identity on the canonical space, with the mean-zero variable
separated from the full time integral. -/
theorem dynkin (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 ≤ T)
    (hv : Moving T F (sourcePower a F)) (hm : Measurable (Function.uncurry F))
    (hn : ∀ t x, 0 ≤ F t x) (hB : ∀ r x, |F r x| ≤ b) :
    Integrable (noiseTerm a d μ T F) (base a) ∧ (∫ ω, noiseTerm a d μ T F ω ∂base a) = 0 ∧
    ∀ᵐ ω ∂base a, IntegrableOn (loss a d μ F ω) (Ioc 0 T) ∧
      transform (F 0) μ - value a d μ F ω T + noiseTerm a d μ T F ω =
        ∫ r in Ioc 0 T, loss a d μ F ω r := by
  have hi := pre_int ha hd μ hT hm hn hB
  obtain ⟨hs,hi',he⟩ := mecke ha hd μ hv hm hi
  refine ⟨hi',he,?_⟩
  filter_upwards [hs,price_formula ha hd μ hv.bb hn hi,good ha hd μ] with ω hω hp hw
  obtain ⟨hr,hq⟩ := path (zero_lt_one.trans ha.1) hd.le hw hT hv
  rw [← post_sum hw hω,show value a d μ F ω 0 = transform (F 0) μ by
      unfold value; rw [state_zero]] at hq
  have hl : IntegrableOn (loss a d μ F ω) (Ioc 0 T) := by
    refine (hr.sub hp.1).congr (ae_of_all _ fun r => ?_)
    exact sub_sub_cancel _ _
  refine ⟨hl,?_⟩
  rw [noiseTerm,hp.2,integral_sub hr hl]
  linarith only [hq]

lemma value_int (a d μ t) (hm : Measurable (Function.uncurry F))
    (hn : ∀ x, 0 ≤ F t x) :
    Integrable (fun ω => value a d μ F ω t) (base a) :=
  .of_bound (mvalue a d μ hm measurable_id' measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun _ => transform_bound hn _)

/-- Uniform cutoff error. The constant uses only the integral of a deterministic
upper bound on the transported test, never the initial mass or the path. -/
theorem error (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 ≤ T)
    (hv : Moving T F (sourcePower a F)) (hm : Measurable (Function.uncurry F))
    (hn : ∀ t x, 0 ≤ F t x) (hB : ∀ r x, |F r x| ≤ b) {C : ℝ → ℝ}
    (hi : IntegrableOn C (Ioc 0 T)) (hc : ∀ r ∈ Ioo 0 T, ∀ x, F r x ≤ C r) :
    transform (F 0) μ - (∫ ω, value a d μ F ω T ∂base a) ∈
      Icc 0 (mixed a d * ∫ r in Ioc 0 T, C r) := by
  obtain ⟨hnz,hmean,he⟩ := dynkin ha hd μ hT hv hm hn hB
  let Z := fun ω => transform (F 0) μ - value a d μ F ω T
  have iz : Integrable Z (base a) := (integrable_const _).sub (value_int a d μ T hm (hn T))
  have ez : transform (F 0) μ - (∫ ω, value a d μ F ω T ∂base a) =
      ∫ ω, Z ω + noiseTerm a d μ T F ω ∂base a := by
    rw [integral_add iz hnz,hmean,add_zero,show Z = _ from
      (rfl : Z = fun ω => transform (F 0) μ - value a d μ F ω T)]
    simp only [Z,integral_sub (integrable_const _) (value_int a d μ T hm (hn T)),
      integral_const,probReal_univ,one_smul]
  have hh : ∀ᵐ ω ∂base a, Z ω + noiseTerm a d μ T F ω ∈
      Icc 0 (mixed a d * ∫ r in Ioc 0 T, C r) := by
    filter_upwards [he] with ω hw
    unfold Z
    rw [hw.2,← integral_const_mul]
    have sub : ∀ᵐ r ∂volume.restrict (Ioc 0 T), r ∈ Ioo 0 T := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    exact ⟨integral_nonneg_of_ae (sub.mono fun r hr =>
      (loss_bound ha hd μ ω (hv.bb r) (hn r) (hc r hr)).1),
      integral_mono_ae hw.1 (hi.const_mul _) (sub.mono fun r hr =>
        (loss_bound ha hd μ ω (hv.bb r) (hn r) (hc r hr)).2)⟩
  rw [ez]
  refine ⟨integral_nonneg_of_ae (hh.mono fun _ h => h.1),?_⟩
  simpa using integral_mono_ae (iz.add hnz) (integrable_const _) (hh.mono fun _ h => h.2)

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.dynkin
#print axioms StableHeat.Cut.Laplace.error

