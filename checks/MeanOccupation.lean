import checks.HeatGivenMean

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


def occupation (P : Measure Ω) (u : SPDE.Density Ω) (I D : Set ℝ) :=
  ∫⁻ w, ∫⁻ t in I, ∫⁻ y in D, ENNReal.ofReal (u t w y) ∂volume ∂volume ∂P

lemma occupation_swap (P : Measure Ω) [IsProbabilityMeasure P]
    (hu : SPDE.Predictable ℱ u) (I D : Set ℝ) :
    occupation P u I D = ∫⁻ t in I, ∫⁻ w, ∫⁻ y in D, ENNReal.ofReal (u t w y) ∂volume ∂P ∂volume := by
  have hm : Measurable (fun q : (Ω × ℝ) × ℝ => u q.1.2 q.1.1 q.2) :=
    hu.meas.comp ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  exact lintegral_lintegral_swap
    (hm.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict D)).aemeasurable

lemma mean_occupation (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    {I : Set ℝ} (hI : MeasurableSet I) (hi : I ⊆ Ioi 0) (hD : MeasurableSet D) :
    occupation P (R.field d μ) I D = ∫⁻ t in I, Cut.diffuse t μ D := by
  rw [occupation_swap P (R.field_pred d μ)]
  exact lintegral_congr_ae ((ae_restrict_mem hI).mono fun _ ht =>
    rain_density_mean R ha hd μ (hi ht) hD)

lemma strip_mass (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    {I : Set ℝ} (hI : MeasurableSet I) (hi : I ⊆ Ioi 0) :
    occupation P (R.field d μ) I univ = ENNReal.ofReal (mass μ) * volume I := by
  rw [mean_occupation R ha hd μ hI hi MeasurableSet.univ]
  simp only [Cut.diffuse_total,setLIntegral_const]

lemma power_after_stopping (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T) :
    flowPower P T (R.field d μ) = ENNReal.ofReal (mass μ) * ENNReal.ofReal T := by
  have h := strip_mass R ha hd μ (measurableSet_Ioc (a := 0) (b := T)) Ioc_subset_Ioi_self
  rw [occupation,Measure.restrict_univ,Real.volume_Ioc,sub_zero] at h
  exact h

end Details

end Manuscript

#print axioms Manuscript.Details.occupation_swap
#print axioms Manuscript.Details.mean_occupation
#print axioms Manuscript.Details.strip_mass
#print axioms Manuscript.Details.power_after_stopping

