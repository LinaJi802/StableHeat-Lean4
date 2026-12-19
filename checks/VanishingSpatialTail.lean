import checks.BoundaryStrips

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]

open Heat
variable {D : Set ℝ} {f : ℝ → ℝ} {e : ℝ × ℝ}


lemma finite_tail_zero (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun r : ℝ => ν (Icc (-r) r)ᶜ) atTop (𝓝 0) := by
  have hm : Antitone (fun r : ℝ => (Icc (-r) r)ᶜ) := fun _ _ h =>
    compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg h) h)
  have hi : (⋂ r : ℝ, (Icc (-r) r)ᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    exact mem_iInter.mp hx |x| ⟨neg_abs_le x, le_abs_self x⟩
  have h := tendsto_measure_iInter_atTop (μ := ν)
    (fun _ => measurableSet_Icc.compl.nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  rw [hi,measure_empty] at h
  exact h

lemma spatial_mean_zero (μ : SPDE.State) (T : ℝ) :
    Tendsto (fun r : ℝ => ∫⁻ t in Ioc (0:ℝ) T, Cut.diffuse t μ (Icc (-r) r)ᶜ)
      atTop (𝓝 0) := by
  have h := tendsto_lintegral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc (0:ℝ) T)) (l := atTop)
    (F := fun r t : ℝ => Cut.diffuse t μ (Icc (-r) r)ᶜ) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal (mass μ))
    (Eventually.of_forall fun _ => (Measure.measurable_coe measurableSet_Icc.compl).comp
      (Cut.mdiffuse measurable_id' measurable_const))
    (Eventually.of_forall fun _ => ae_of_all _ fun t =>
      (measure_mono (subset_univ _)).trans_eq (Cut.diffuse_total t μ))
    (by rw [setLIntegral_const,Real.volume_Ioc]; finiteness)
    (ae_of_all _ fun t => finite_tail_zero (Cut.diffuse t μ))
  simpa only [lintegral_zero] using h

theorem uniform_spatial_tail (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ T)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ d > 0,
      occupation P (R.field d μ) (Ioc (0:ℝ) T) (Icc (-r) r)ᶜ < ε := by
  filter_upwards [(spatial_mean_zero μ T).eventually (gt_mem_nhds he)] with r hr d hd
  exact (mean_occupation R ha hd μ measurableSet_Ioc Ioc_subset_Ioi_self
    measurableSet_Icc.compl).trans_lt hr

end Details

end Manuscript

#print axioms Manuscript.Details.finite_tail_zero
#print axioms Manuscript.Details.spatial_mean_zero
#print axioms Manuscript.Details.uniform_spatial_tail

