import checks.Specification

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {a : ℝ} {N : Ω → Measure Mark} {μ : State}
  {X : Path Ω} {v : Density Ω}

/-- Total mass on a compact interval is bounded pathwise. -/
lemma finite_maximum {q : ℝ≥0 → State} (hq : IsCadlag q) (T : ℝ≥0) :
    (⨆ t ∈ Icc 0 T, (q t : Measure ℝ) univ) < ∞ := by
  have h := hq.continuous_comp (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact h
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  refine lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup₂_le fun t ht => ?_) ENNReal.ofReal_lt_top
  rw [← FiniteMeasure.ennreal_mass, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC _ ⟨t,ht,rfl⟩))

/-- Lines 118–122. One exceptional set suffices for all time horizons and
all bounded continuous tests. The nonnegative integral cannot be infinite. -/
theorem local_budget (S : Solution a P 𝓕 N μ X v) (ha : 0 ≤ a) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0, ∀ φ : BoundedContinuousFunction ℝ ℝ,
    let B := (T : ℝ≥0∞) * ENNReal.ofReal (‖φ‖^a) *
      (⨆ t ∈ Icc 0 T, (X t w : Measure ℝ) univ)
    (∫⁻ s in Ioc (0:ℝ) T, ∫⁻ y, ENNReal.ofReal (|φ y| ^ a * v s.toNNReal w y)) ≤ B ∧
    B < ∞ := by
  filter_upwards [S.2.1,Measure.ae_ae_of_ae_prod S.2.2.2.2.1] with w hc hw
  intro T φ
  have ht := finite_maximum hc T
  let M := ⨆ t ∈ Icc 0 T, (X t w : Measure ℝ) univ
  let C := ENNReal.ofReal (‖φ‖ ^ a)
  refine ⟨?_,ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.coe_lt_top)
    ENNReal.ofReal_lt_top) ht⟩
  change _ ≤ (T : ℝ≥0∞) * C * M
  have he : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), (X s.toNNReal w : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (v s.toNNReal w y) :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hw
  calc
    _ ≤ ∫⁻ _s in Ioc (0:ℝ) T, C*M := by
      refine lintegral_mono_ae ?_
      filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with s heq hs
      have hm : (X s.toNNReal w : Measure ℝ) univ ≤ M :=
        le_iSup₂_of_le s.toNNReal ⟨bot_le, by simpa using Real.toNNReal_le_toNNReal hs.2⟩ le_rfl
      refine le_trans ?_ (mul_le_mul_right hm C)
      rw [heq, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        ← lintegral_const_mul' _ _ (show C ≠ ∞ from ENNReal.ofReal_ne_top)]
      apply lintegral_mono
      intro y
      dsimp only
      rw [ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg _) _)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      exact rpow_le_rpow (abs_nonneg _) (φ.norm_coe_le_norm y) ha
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ, Real.volume_Ioc,sub_zero,
        ENNReal.ofReal_coe_nnreal]
      ac_rfl

end Manuscript

#print axioms Manuscript.finite_maximum
#print axioms Manuscript.local_budget

