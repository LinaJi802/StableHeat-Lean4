import checks.PackingStatement
import checks.ExpectedMassProof
import checks.BandLawProof
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection (relax major weight weight_pos)
open Selection.Randomized (grade_pos widened lowerJump Conditions)
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}

def Triggered (a : ℝ) (U : Selection.Rule) (ν : State) (x v z : ℝ) : Prop :=
  Trigger a U.η U.L (levels U.H) U.j U.K ν x v z

lemma Triggered.pass (h : Triggered a U ν x v z) :
    Mix.Pass (relax U.H) a U.L U.η U.j x ν v ∧ ν ∈ U.K := by
  have hg := h.2.2
  rw [grade_eq] at hg
  exact grade_pos hg

lemma Triggered.positive (h : Triggered a U ν x v z) : 0 < v :=
  pos_of_mul_pos_right ((relax U.H).p₁.trans_le h.pass.1.1.1)
    (Mix.pulse_pos a (Mix.grid_pos U.j)).le

theorem Triggered.bounds (h : Triggered a U ν x v z) (hs : Conditions a d B K U) :
    JumpBounds a d (lowerJump a (relax U.H)) (major a (relax U.H)) U.j v z := by
  have ha := zero_lt_one.trans hs.ha.1
  have hz := h.2.1
  rw [band_eq ha] at hz
  obtain ⟨he,hm,hl⟩ := Selection.Randomized.injection_bounds hs.ha hs.hd h.positive.le
    h.pass.1.1 hz
  unfold JumpBounds credit
  rw [hi_eq ha,lo_eq ha]
  exact ⟨h.positive,(show _ ∈ Icc _ _ from he ▸ hm),⟨Cut.J_nn ..,hl⟩,he⟩

theorem acceptance (F : Cutoff.Construction) (a : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (η L : ℝ) (H : Levels) (J : ℕ) (D : Set State) (d : ℝ) (μ : State) :
    Acceptance F a B K η L H J D d μ := by
  intro n u S A hs hu hg
  have h := pathwise a hB hK J S (fun p hp => ((hs.1 p).mp hp).1.1) hs.2.2
    (proposed F a η L H J D d μ n u S)
  refine ⟨h.2 A hg,fun p hp => ?_⟩
  have hp' := hg.1 hp
  have he := ((hs.1 p).mp hp').1
  have hr := (hu _).1.trans (((hg.2 p hp').mp hp).1)
  refine ⟨Selection.Randomized.box_space he.1,⟨he.2.1,hs.2.1 p hp'⟩,?_⟩
  exact pos_of_mul_pos_right hr (Real.rpow_nonneg (Mix.grid_pos J).le _)

end Marks

end Manuscript

#print axioms Manuscript.Marks.Triggered.pass
#print axioms Manuscript.Marks.Triggered.positive
#print axioms Manuscript.Marks.Triggered.bounds
#print axioms Manuscript.Marks.acceptance

