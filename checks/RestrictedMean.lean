import checks.PaddedDifference

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}

variable [IsProbabilityMeasure P]
def fluctMean (P : Measure Ω) (u : SPDE.Density Ω) (μ : SPDE.State) (e z : ℝ × ℝ) :=
  ∫ w, noiseError μ u e (z,w) ∂P

lemma fluctMean_budget (P : Measure Ω) [IsProbabilityMeasure P] (hL : MeasurableSet L)
    (hb : Budget ((volume.restrict L).prod P) (noiseError μ u e) C) :
    Budget volume (L.indicator (fluctMean P u μ e)) C ∧
    ∀ᵐ z ∂volume, z ∈ L → Budget P (fun w => noiseError μ u e (z,w)) (fluctMean P u μ e z) := by
  refine ⟨⟨ae_of_all _ (indicator_nonneg (fun z _ => integral_nonneg fun _ => abs_nonneg _)),
    (integrable_indicator_iff hL).mpr hb.int.integral_prod_left,?_⟩,?_⟩
  · rw [integral_indicator hL]
    exact (integral_prod _ hb.int).symm.trans_le hb.le
  · exact (ae_restrict_iff' hL).mp <| hb.int.prod_right_ae.mono fun _ hi =>
      ⟨ae_of_all _ (fun _ => abs_nonneg _),hi,le_rfl⟩

lemma increment_meas (hm : Measurable (uncurry U)) (e : ℝ × ℝ) :
    Measurable (fun p : (ℝ × ℝ) × Ω => |translatedDifference (U p.2) e p.1|) :=
  continuous_abs.measurable.comp ((hm.comp (measurable_snd.prodMk
    (measurable_fst.add measurable_const))).sub (hm.comp measurable_swap))

lemma shift_point (hu : SPDE.Predictable ℱ u)
    (hb : ∀ z, Budget P (fun w => padded T u w z) (heatBox T μ z))
    (hz : z ∈ overlapSet L T e → Budget P (fun w => noiseError μ u e (z,w))
      (fluctMean P u μ e z)) :
    Budget P (fun w => |translatedDifference (padded T u w) e z|)
      ((overlapSet L T e).indicator (fluctMean P u μ e) z +
        |translatedDifference (heatBox T μ) e z| + 2 * Lᶜ.indicator (heatBox T μ) z) := by
  have hm : Measurable (fun w => |translatedDifference (padded T u w) e z|) :=
    (increment_meas (padded_meas T hu) e).comp (f := fun w => (z,w)) measurable_prodMk_left
  by_cases h : z ∈ overlapSet L T e
  · rw [indicator_of_mem h,indicator_of_notMem (notMem_compl_iff.mpr h.1),mul_zero,add_zero]
    have hi := Budget.constant P (abs_nonneg (translatedDifference (heatBox T μ) e z))
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_mul] at hi
    exact ((hz h).add hi).mono hm (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ fun w => decomposition_delta T u μ w h.2.1.2 h.2.2.2)
  rw [indicator_of_notMem h,zero_add]
  refine (((hb (z+e)).add (hb z)).bigger (exterior _ _ h)).mono hm
    (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [(hb (z+e)).nn,(hb z).nn] with w h₁ h₂
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h₁,abs_of_nonneg h₂])

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.fluctMean_budget
#print axioms Manuscript.Mesh.increment_meas
#print axioms Manuscript.Mesh.shift_point

