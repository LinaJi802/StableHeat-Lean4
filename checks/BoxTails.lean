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

def box (n : ℕ) := Ioc (-(n:ℝ)) n ×ˢ Ioc (-(n:ℝ)) n

lemma box_meas (n) : MeasurableSet (box n) := measurableSet_Ioc.prod measurableSet_Ioc

lemma box_finite (n) : volume (box n) < ∞ := by
  rw [box,Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top

lemma box_covers (z : ℝ × ℝ) : ∀ᶠ n in atTop, z ∈ box n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |z.1|),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |z.2|)] with n h₁ h₂
  exact ⟨⟨(abs_lt.mp h₁).1,(abs_lt.mp h₁).2.le⟩,
    ⟨(abs_lt.mp h₂).1,(abs_lt.mp h₂).2.le⟩⟩

def tail (L : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) := ∫ z in Lᶜ, f z

lemma tail_zero (hf : Integrable f) : Tendsto (fun n => tail (box n) f) atTop (𝓝 0) := by
  have he (n) : tail (box n) f = ∫ z, (box n)ᶜ.indicator f z :=
    (integral_indicator (box_meas n).compl).symm
  simp_rw [he]
  rw [← integral_zero (ℝ × ℝ) ℝ]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => (hf.indicator (box_meas n).compl).aestronglyMeasurable)
    hf.norm (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · by_cases h : z ∈ (box n)ᶜ <;> simp [h]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [box_covers z] with n hn
    exact (indicator_of_notMem (notMem_compl_iff.mpr hn) _).symm

lemma translation_L1 (hf : Integrable f) (e) : Integrable (translatedDifference f e) :=
  ((measurePreserving_add_right volume e).integrable_comp_of_integrable hf).sub hf

lemma translation_budget_one (hf : Integrable f) (e) :
    Budget volume (fun z => |translatedDifference f e z|)
      (kernelNorm 1 (translatedDifference f e)) :=
  ⟨ae_of_all _ fun _ => abs_nonneg _,(translation_L1 hf e).abs,
    (kernel_one (translation_L1 hf e)).symm.le⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.box_finite
#print axioms Manuscript.Mesh.box_covers
#print axioms Manuscript.Mesh.tail_zero
#print axioms Manuscript.Mesh.translation_L1
#print axioms Manuscript.Mesh.translation_budget_one

