import checks.RegularMeanExact
import checks.RegularMassIntegral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}

def flowPower (P : Measure Ω) (T : ℝ) (u : SPDE.Density Ω) :=
  ∫⁻ w, ∫⁻ t in Ioc (0:ℝ) T, ∫⁻ y, ENNReal.ofReal (u t w y) ∂volume ∂volume ∂P

lemma cutRoot_power (ha : 0 < a) (T : ℝ) (hn : ∀ t w y, 0 ≤ u t w y) :
    inputPower P a T (cutRoot a u) = flowPower P T u := by
  refine lintegral_congr fun w => lintegral_congr fun t => lintegral_congr fun y => ?_
  rw [cutRoot,abs_of_nonneg (root_nonneg a (hn t w y)),root_pow ha (hn t w y)]

lemma switch_field (hu : SPDE.Predictable ℱ u) (P : Measure Ω) [IsProbabilityMeasure P] (T) :
    flowPower P T u = ∫⁻ t in Ioc (0:ℝ) T, ∫⁻ w, ∫⁻ y,
      ENNReal.ofReal (u t w y) ∂volume ∂P ∂volume := by
  have hm : Measurable (fun q : (Ω × ℝ) × ℝ => u q.1.2 q.1.1 q.2) :=
    hu.meas.comp ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  exact lintegral_lintegral_swap hm.ennreal_ofReal.lintegral_prod_right'.aemeasurable

variable [IsProbabilityMeasure P]
theorem field_power (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (T) :
    flowPower P T (R.field d μ) = ENNReal.ofReal (mass μ) * ENNReal.ofReal T := by
  rw [switch_field (R.field_pred d μ)]
  refine Eq.trans (lintegral_congr_ae (g := fun _ => ENNReal.ofReal (mass μ)) ?_) ?_
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => field_total_mean R ha hd μ ht.1
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero]

end Details

end Manuscript

#print axioms Manuscript.Details.cutRoot_power
#print axioms Manuscript.Details.field_power

