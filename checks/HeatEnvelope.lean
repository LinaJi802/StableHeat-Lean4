import checks.TimeSlab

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

lemma heatBox_budget (hT : 0 ≤ T) (μ : SPDE.State) :
    Budget volume (heatBox T μ) (T * mass μ) := by
  refine Budget.of_cap (heatBox_meas _ _) (ae_of_all _ (heatBox_nn _ _))
    (mul_nonneg hT (mass_nn μ)) ?_
  have hm : Measurable (fun z : ℝ × ℝ => M z.1 z.2 μ) :=
    Physical.mM measurable_const measurable_fst measurable_snd
  have hi : (fun z => ENNReal.ofReal (heatBox T μ z)) =
      (band T).indicator (fun z => ENNReal.ofReal (M z.1 z.2 μ)) := by
    ext z
    by_cases h : z ∈ band T <;> simp [heatBox,h]
  rw [hi,lintegral_indicator (band_meas _),band_measure,strip,
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (mass μ)) ?_).trans ?_
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (Joint.M_budget μ ht.1).cap
  rw [spanTime,setLIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.ofReal_mul hT,mul_comm]

variable [IsProbabilityMeasure P]

lemma field_point_budget (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (ht : 0 < t) (x) :
    Budget P (fun w => R.field d μ t w x) (M t x μ) := by
  have h := Cut.density_budget ha hd μ ht x
  have hm := (Cut.predictable a d μ).sample t x
  refine Budget.of_cap ((R.field_pred d μ).sample t x)
    (R.config_law.quasiMeasurePreserving.ae h.nn) h.pos ?_
  exact (R.config_law.lintegral_comp hm.ennreal_ofReal).trans_le h.cap

theorem padded_budget (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (T z) :
    Budget P (fun w => padded T (R.field d μ) w z) (heatBox T μ z) := by
  by_cases hz : z ∈ band T
  · simp only [padded,heatBox,indicator_of_mem hz,Joint.panel]
    exact field_point_budget R ha hd μ (band_mem.mp hz).1 _
  simp only [padded,heatBox,indicator_of_notMem hz]
  exact ⟨ae_of_all _ fun _ => le_rfl,integrable_zero _ _ _,(integral_zero _ _).le⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.heatBox_budget
#print axioms Manuscript.Mesh.field_point_budget
#print axioms Manuscript.Mesh.padded_budget

