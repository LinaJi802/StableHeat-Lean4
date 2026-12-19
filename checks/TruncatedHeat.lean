import checks.RegularWeak
import checks.HeatPowerMass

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

def windowK (T : ℝ) (z : ℝ × ℝ) :=
  if z.1 ∈ Ioc (0:ℝ) T then heatTest z.1 z.2 0 else 0

def translatedDifference (W : ℝ × ℝ → ℝ) (e z : ℝ × ℝ) := W (z+e) - W z

def fromKernel (W : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (s y : ℝ) := W (z-(s,y))

lemma windowK_eq (T z) :
    windowK T z = (Ioc (0:ℝ) T).indicator (fun t => Heat.K t z.2) z.1 := by
  simp [windowK,indicator_apply,heatTest,Heat.K]

lemma windowK_meas (T) : Measurable (windowK T) := by
  simp_rw [funext (windowK_eq T),indicator_apply]
  exact Measurable.ite (measurable_fst measurableSet_Ioc) (by unfold Heat.K; fun_prop) measurable_const

lemma windowK_nn (T z) : 0 ≤ windowK T z := by
  unfold windowK
  split
  · exact (heatTest_data (mem_Ioc.mp ‹_›).1 _).nn _
  exact le_rfl

lemma translatedDifference_meas (hm : Measurable W) (e) :
    Measurable (translatedDifference W e) :=
  (hm.comp (measurable_id'.add measurable_const)).sub hm

lemma fromKernel_meas (hm : Measurable W) (z) :
    Measurable (uncurry (fromKernel W z)) := hm.comp (measurable_const.sub measurable_id')

lemma fromWindow (hz : z.1 ≤ T) (hs : 0 < s) (y) :
    fromKernel (windowK T) z s y = interiorK z.1 z.2 s y := by
  simp only [fromKernel,windowK,Prod.fst_sub,Prod.snd_sub,mem_Ioc,interiorK]
  simp [sub_pos,show z.1 - s ≤ T by linarith,heatTest]

end Details

end Manuscript

#print axioms Manuscript.Details.windowK_eq
#print axioms Manuscript.Details.windowK_meas
#print axioms Manuscript.Details.windowK_nn
#print axioms Manuscript.Details.translatedDifference_meas
#print axioms Manuscript.Details.fromKernel_meas
#print axioms Manuscript.Details.fromWindow

