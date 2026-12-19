import checks.SegmentAtoms

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

def inverted (u u' : Density Ω) : Set (Ω × Mark) :=
  {q | q.2.1 ≤ 1 ∧ u q.2.1 q.1 q.2.2.1 < u' q.2.1 q.1 q.2.2.1}

omit [IsProbabilityMeasure P] in
lemma inverted_pred (h : Predictable ℱ u) (h' : Predictable ℱ u') :
    MeasurableSet[predict ℱ] (inverted u u') := by
  let _ := predict ℱ
  exact (measurableSet_le (predict_mark ℱ).fst measurable_const).inter
    (measurableSet_lt (predict_field h) (predict_field h'))

omit [IsProbabilityMeasure P] in
lemma ordered_intensity (H : Twin N μ η X Y u u') :
    P.prod (intensity a) (inverted u u') = 0 := by
  have hm := predict_le ℱ _ (inverted_pred H.high.predictable H.low.predictable)
  suffices hh : ∀ᵐ q ∂P.prod (intensity a), q ∈ (inverted u u')ᶜ by
    simpa only [ae_iff,mem_compl_iff,not_not,ofPred_mem_eq] using hh
  refine (Measure.ae_prod_iff_ae_ae hm.compl).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (H.scene le_rfl le_rfl)] with w hw
  refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm.compl)).mpr ?_
  rw [ae_restrict_iff' measurableSet_Ioc] at hw
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hw] with t ht he
  by_cases h : t ≤ 1
  · exact (Measure.quasiMeasurePreserving_fst.ae (ht ⟨he,h⟩).order).mono
      fun _ hy hc => hy.not_gt hc.2
  exact ae_of_all _ fun _ hc => h hc.1

theorem ordered_atoms (H : Twin N μ η X Y u u') :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ 1 → N.N w {p} ≠ 0 →
      u' p.1 w p.2.1 ≤ u p.1 w p.2.1 := by
  filter_upwards [N.avoids (inverted_pred H.high.predictable H.low.predictable)
    (ordered_intensity H)] with w hw p ht hp
  exact le_of_not_gt fun he =>
    hp (measure_mono_null (singleton_subset_iff.mpr (show p ∈ Prod.mk w ⁻¹' inverted u u' from ⟨ht,he⟩)) hw)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.ordered_intensity
#print axioms StableHeat.Growth.Sampling.ordered_atoms

