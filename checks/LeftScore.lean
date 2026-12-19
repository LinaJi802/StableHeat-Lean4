import checks.ScoreProof
import checks.LeftAtEveryTime
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection.Randomized
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}

theorem reading_eq (a L : ℝ) (J : ℕ) (x : ℝ) (ν : State) (v : ℝ) :
    reading a L J x ν v = observe a L J x ν v := by
  have h : Scales.total ν = SPDE.mass ν := SPDE.eval_one _
  unfold observe reading
  rw [h]
  simp only [Statement.ledger_eq]
  rfl

theorem grade_eq (U : Selection.Rule) (a x : ℝ) (ν : State) (v : ℝ) :
    grade a U.η U.L (levels U.H) U.j U.K x ν v =
      Selection.Randomized.grade U a x ν v := by
  unfold grade Selection.Randomized.grade
  rw [taper_eq,reading_eq]

theorem pre_eq (ha : 0 < a) (hd : 0 < d) {n : Measure Mark}
    (hg : Cut.Good a d μ (Cloud.bins a n)) {t : ℝ} (ht : 0 < t) :
    before (build a) d μ n t = Cut.state a d μ t (Cloud.wipe t (Cloud.bins a n)) :=
  (hg.wipe_left ha hd.le ht).symm

theorem field_eq (a d : ℝ) (μ : State) (n : Measure Mark) (t x : ℝ) :
    (build a).density d μ n t x = Cut.density a d μ t (Cloud.wipe t (Cloud.bins a n)) x := by
  rw [Cut.density,Cut.limit_wipe a d μ le_rfl,Cut.history_limit]
  rfl

theorem score_eq (U : Selection.Rule) (ha : 0 < a) (hd : 0 < d) {n : Measure Mark}
    (hg : Cut.Good a d μ (Cloud.bins a n)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    score (build a) a U.η U.L (levels U.H) U.j U.K d μ n t x =
    rating U a d μ (Cloud.bins a n) t x := by
  rw [score,pre_eq ha hd hg ht,field_eq,grade_eq]
  rfl

end Marks

end Manuscript

#print axioms Manuscript.Marks.reading_eq
#print axioms Manuscript.Marks.grade_eq
#print axioms Manuscript.Marks.pre_eq
#print axioms Manuscript.Marks.field_eq
#print axioms Manuscript.Marks.score_eq

