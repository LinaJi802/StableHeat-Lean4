import checks.MarkCode

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
open scoped Classical

def detected : Set Counts := {C | ∃ t, C t (3,0) ≠ 0}

def below (i : Questions) : Set Counts := {C | ∃ t, C t (3,0) ≠ 0 ∧ C t i = 0}

def observed (C : Counts) : Code := fun i => if C ∈ below i then 1 else 0

/-- A time coordinate of zero denotes absence of any selected point. -/
def readPoint (C : Counts) : Mark :=
  if C ∈ detected then code_embedding.invFun (observed C) else (0,0,0)

lemma test_meas (t i) : MeasurableSet {C : Counts | C t i = 0} :=
  ((measurable_pi_apply i).comp (measurable_pi_apply t)) (measurableSet_singleton _)

lemma detected_meas : MeasurableSet detected := by
  rw [detected,ofPred_exists]
  exact MeasurableSet.iUnion fun t => (test_meas _ _).compl

lemma below_meas (i : Questions) : MeasurableSet (below i) := by
  rw [below,ofPred_exists]
  exact MeasurableSet.iUnion fun t => (test_meas _ _).compl.inter (test_meas _ _)

lemma readPoint_meas : Measurable readPoint := by
  have ho : Measurable observed := Measurable.of_eval fun i =>
    Measurable.ite (below_meas i) measurable_const measurable_const
  exact Measurable.ite detected_meas (code_embedding.measurable_invFun.comp ho) measurable_const

lemma readPoint_empty {C : Counts} (h : C ∉ detected) : readPoint C = (0,0,0) :=
  ite_eq_right h

lemma readPoint_eq {C : Counts} (h : C ∈ detected)
    (he : ∀ i : Questions, C ∈ below i ↔ coord p i.1 < (i.2:ℝ)) : readPoint C = p := by
  have hc : observed C = code p := by
    funext i
    exact if_congr (he i) rfl rfl
  rw [readPoint,ite_eq_left h,hc,code_embedding.leftInverse_invFun]

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.test_meas
#print axioms Manuscript.Details.FindMark.detected_meas
#print axioms Manuscript.Details.FindMark.below_meas
#print axioms Manuscript.Details.FindMark.readPoint_meas
#print axioms Manuscript.Details.FindMark.readPoint_empty
#print axioms Manuscript.Details.FindMark.readPoint_eq

