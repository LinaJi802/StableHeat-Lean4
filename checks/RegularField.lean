import StableHeat.Recode.Regular
import StableHeat.WeakLp.Power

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

def cutRoot (a : ℝ) (u : SPDE.Density Ω) : SPDE.Density Ω :=
  fun t w x => root a (u t w x)

def cutJump (a d : ℝ) (u : SPDE.Density Ω) : Poisson.Field Ω :=
  fun w p => Cut.J a d (u p.1 w p.2.1) p.2.2

lemma cutRoot_pred (a) (hu : SPDE.Predictable ℱ u) : SPDE.Predictable ℱ (cutRoot a u) := by
  let _ := SPDE.pred ℱ
  unfold SPDE.Predictable at hu ⊢
  exact hu.pow measurable_const

lemma cutJump_known (a d) (hu : SPDE.Predictable ℱ u) : Known ℱ (cutJump a d u) := by
  let _ := predict ℱ
  exact (((predict_field (cutRoot_pred a hu)).mul (predict_mark ℱ).snd.snd).sub
    measurable_const).max measurable_const

lemma cutJump_control (a T) (P : Measure Ω) (u : SPDE.Density Ω) (hd : 0 ≤ d) :
    Poisson.Controlled P a T (cutJump a d u) (cutRoot a u) := by
  refine ae_of_all _ fun q _ => ?_
  rw [cutJump,abs_of_nonneg (Cut.J_nn _ _ _ _)]
  exact max_le ((sub_le_self _ hd).trans (le_abs_self _)) (abs_nonneg _)

omit m in
lemma cutJump_segment (a d) (u : SPDE.Density Ω) (t) :
    segmentField (cutJump a d u) 0 t = cutInput a d u (fun _ => 1) 0 t := by
  ext w p
  simp [cutInput,cutJump,segmentField]

end Details

end Manuscript

#print axioms Manuscript.Details.cutRoot_pred
#print axioms Manuscript.Details.cutJump_known
#print axioms Manuscript.Details.cutJump_control
#print axioms Manuscript.Details.cutJump_segment

