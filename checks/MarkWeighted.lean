import checks.ShotMild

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
variable {x y h c e C : ℝ} {B D : ℝ → ℝ → ℝ}

def weightedJump (a d : ℝ) (u : SPDE.Density Ω) (B : ℝ → ℝ → ℝ) : Poisson.Field Ω :=
  fun w p => B p.1 p.2.1 * cutJump a d u w p

def weightedRoot (a : ℝ) (u : SPDE.Density Ω) (B : ℝ → ℝ → ℝ) : SPDE.Density Ω :=
  fun r w y => B r y * cutRoot a u r w y

lemma weightedJump_known (a d) (hu : SPDE.Predictable ℱ u) (hb : Measurable (uncurry B)) :
    Known ℱ (weightedJump a d u B) := by
  let _ := predict ℱ
  have hp := predict_mark ℱ
  exact (hb.comp (hp.fst.prodMk hp.snd.fst)).mul (cutJump_known a d hu)

lemma weightedJump_control (a T) (P : Measure Ω) (u : SPDE.Density Ω) (B) (hd : 0 ≤ d) :
    Poisson.Controlled P a T (weightedJump a d u B) (weightedRoot a u B) := by
  filter_upwards [cutJump_control a T P u hd] with q h hq
  simp only [weightedJump,linearField,weightedRoot,mul_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [linearField,abs_mul] using h hq) (abs_nonneg _)

lemma shot_segment (ha : 0 < a) (hd : 0 ≤ d) (μ : SPDE.State) (x) (htT : t ≤ T) :
    segmentField (weightedJump a d (Cut.density a d μ) (interiorK t x)) 0 T =
      shot a d μ t x t := by
  ext w p
  simp only [segmentField,weightedJump,cutJump,shot,Cut.reward,Cut.size_J ha hd,interiorK,
    mem_Ioc,mul_comm]
  split_ifs <;> first | rfl | simp
  all_goals grind

end Details

end Manuscript

#print axioms Manuscript.Details.weightedJump_known
#print axioms Manuscript.Details.weightedJump_control
#print axioms Manuscript.Details.shot_segment

