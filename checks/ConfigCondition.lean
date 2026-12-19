import checks.RainAverage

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

variable {A : Set Ω} {D : Set (Measure StableHeat.Mark)} {Z : World → ℝ}


lemma config_early_integral (R : Rain a P ℱ) (s) (hm : Measurable Z) (hD : MeasurableSet D) :
    (∫ w in (early s ∘ R.N) ⁻¹' D, Z (R.config w) ∂P) =
    ∫ w in (early s ∘ Cloud.N) ⁻¹' D, Z w ∂base a := by
  have he : (early s ∘ R.N) ⁻¹' D =ᵐ[P] R.config ⁻¹' ((early s ∘ Cloud.N) ⁻¹' D) := by
    filter_upwards [R.reads] with w hw
    change Cloud.N (R.config w) = R.N w at hw
    simp only [mem_preimage,comp_apply,hw]
  have hs := (flow a).le _ _ (early_adapted a s hD)
  rw [setIntegral_congr_set he,← setIntegral_map hs hm.aestronglyMeasurable
    R.config_law.measurable.aemeasurable,R.config_law.map_eq]

lemma average_zero (R : Rain a P ℱ) (hs : 0 ≤ s) (hm : Measurable Z)
    (hi : Integrable Z (base a))
    (hz : ∀ A, MeasurableSet[flow a s] A → (∫ w in A, Z w ∂base a) = 0) :
    rainAverage R s Z ∘ (early s ∘ R.N) =ᵐ[P] fun _ => 0 := by
  let E := early s ∘ R.N
  have he : Measurable E := (R.early_meas hs).mono (ℱ.le s) le_rfl
  have hu := (integrableOn_univ.mp (average_set R hs hm hi MeasurableSet.univ).1)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' he.comap_le
    (fun _ _ _ => hu.integrableOn) (fun _ _ _ => (integrable_const _).integrableOn)
    ?_ ((average_meas R s hm).comp (comap_measurable E)).aestronglyMeasurable
    aestronglyMeasurable_const
  rintro _ ⟨D,hD,rfl⟩ _
  rw [integral_zero]
  exact (average_set R hs hm hi (R.early_meas hs hD)).2.symm.trans
    ((config_early_integral R s hm hD).trans (hz _ (early_adapted a s hD)))

/-- The original noise may live on a richer filtration than the canonical one. -/
theorem conditional_lift (R : Rain a P ℱ) (hs : 0 ≤ s) (hm : Measurable Z)
    (hi : Integrable Z (base a))
    (hz : ∀ A, MeasurableSet[flow a s] A → (∫ w in A, Z w ∂base a) = 0)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, Z (R.config w) ∂P) = 0 := by
  refine (average_set R hs hm hi hA).2.trans ?_
  exact (integral_congr_ae (ae_restrict_of_ae (average_zero R hs hm hi hz))).trans (integral_zero _ _)

end Details

end Manuscript

#print axioms Manuscript.Details.config_early_integral
#print axioms Manuscript.Details.average_zero
#print axioms Manuscript.Details.conditional_lift

