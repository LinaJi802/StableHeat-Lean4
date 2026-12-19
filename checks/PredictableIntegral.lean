import checks.HistoryDensity

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

variable {Q' : Measure Ω} {ρ' : Ω × Mark → ℝ≥0∞} {Z : ℝ → Ω → ℝ≥0∞}
  {Z₀ : Track Ω} {p : Mark} {F₀ : Ω × Mark → ℝ≥0∞}

lemma history_test [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (Lw : PastLaw Q Q' ℱ T (high L)) (hl : Trace Q ℱ T L L₀) (hs : s ∈ Ioc 0 T)
    {V : Ω → ℝ≥0∞} (hv : Measurable[history ℱ s] V) :
    (∫⁻ w, V w ∂Q') = ∫⁻ w, high L₀ s w * V w ∂Q := by
  have hm : Measurable (high L₀ s) :=
    ((Earlier.past_sample hl.past s).mono (history_le ℱ s) le_rfl).ennreal_ofReal
  rw [← lintegral_trim (history_le ℱ s) hv,earlier_density Lw hl hs,
    lintegral_trim (history_le ℱ s) hv]
  exact lintegral_withDensity_eq_lintegral_mul Q hm (hv.mono (history_le ℱ s) le_rfl)

lemma tick_time (a s t : ℝ) :
    ∀ᵐ p ∂ticks a s t, p.1 ∈ Ioc s t :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

theorem roll_density [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (Lw : PastLaw Q Q' ℱ T (high L)) (hl : Trace Q ℱ T L L₀) (hs : 0 ≤ s) (ht : t ≤ T)
    (hf : MarkTest ℱ F₀) (a) :
    (∫⁻ q, F₀ q ∂roll Q' a s t) =
      ∫⁻ q, ENNReal.ofReal (pastValue L₀ q) * F₀ q ∂roll Q a s t := by
  have hm : Measurable (fun q => ENNReal.ofReal (pastValue L₀ q) * F₀ q) :=
    hl.past.mark.meas.ennreal_ofReal.mul hf.meas
  rw [roll,roll,lintegral_prod_symm _ hf.meas.aemeasurable,
    lintegral_prod_symm _ hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [tick_time a s t] with p hp
  exact history_test Lw hl (Ioc_subset_Ioc hs ht hp) (history_sample hf p)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.history_test
#print axioms StableHeat.Growth.Sampling.Quadratic.roll_density

