import checks.WindowLp
import checks.RegularPower
import StableHeat.Strong.Layer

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
variable {x y h c C : ℝ} {B D : ℝ → ℝ → ℝ} {W U : ℝ × ℝ → ℝ}
  {e z q : ℝ × ℝ} {L : Set (ℝ × ℝ)}

def markEnergy (a : ℝ) (u : SPDE.Density Ω) (W : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) (p : Ω × ℝ × ℝ) :=
  ENNReal.ofReal (|W (z-p.2)| ^ a) * ENNReal.ofReal (Joint.panel u p.1 p.2)

lemma markEnergy_meas (a) (hu : SPDE.Predictable ℱ u) (hm : Measurable W) :
    Measurable (uncurry (markEnergy a u W)) :=
  ((continuous_abs.measurable.comp (hm.comp (measurable_fst.sub measurable_snd.snd))).pow_const
    a).ennreal_ofReal.mul ((Joint.mpanel hu).comp measurable_snd).ennreal_ofReal

lemma field_occupation (P : Measure Ω) (T : ℝ) (hu : SPDE.Predictable ℱ u) :
    (∫⁻ p, ENNReal.ofReal (Joint.panel u p.1 p.2) ∂P.prod (strip T)) = flowPower P T u := by
  refine (lintegral_prod _ (Joint.mpanel hu).ennreal_ofReal.aemeasurable).trans ?_
  exact lintegral_congr fun w => lintegral_prod _
    ((Joint.mpanel hu).comp measurable_prodMk_left).ennreal_ofReal.aemeasurable

lemma markEnergy_input (P : Measure Ω) (T) (ha : 0 < a) (hu : SPDE.Predictable ℱ u)
    (hn : ∀ t w x, 0 ≤ u t w x) (hm : Measurable W) (z) :
    (∫⁻ p, markEnergy a u W z p ∂P.prod (strip T)) =
      inputPower P a T (weightedRoot a u (fromKernel W z)) := by
  have hm' : Measurable (markEnergy a u W z) :=
    (markEnergy_meas a hu hm).of_uncurry_left
  refine (lintegral_prod _ hm'.aemeasurable).trans (lintegral_congr fun w => ?_)
  refine (lintegral_prod _ (hm'.comp measurable_prodMk_left).aemeasurable).trans
    (lintegral_congr fun r => lintegral_congr fun y => ?_)
  simp only [Function.comp_apply,markEnergy,weightedRoot,cutRoot,fromKernel,abs_mul,Joint.panel,
    abs_of_nonneg (root_nonneg a (hn r w y)),
    mul_rpow (abs_nonneg _) (root_nonneg a (hn r w y)),root_pow ha (hn r w y),
    ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg _) _)]

end Details

end Manuscript

#print axioms Manuscript.Details.markEnergy_meas
#print axioms Manuscript.Details.field_occupation
#print axioms Manuscript.Details.markEnergy_input

