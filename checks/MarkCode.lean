import checks.StrongRestart
import StableHeat.Pack.Roster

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
/-- Time, position and jump coordinate. The extra zero coordinate is
    used to ask for an unrestricted count. -/
def coord (p : Mark) : ℕ → ℝ
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2
  | _ => 0

lemma coord_meas (i) : Measurable (fun p => coord p i) := by
  match i with
  | 0 => exact measurable_fst
  | 1 => exact measurable_snd.fst
  | 2 => exact measurable_snd.snd
  | _+3 => exact measurable_const

abbrev Questions := ℕ × ℚ
abbrev Code := Questions → ℕ
abbrev Counts := ℚ → Questions → ℝ≥0∞

def code (p : Mark) : Code := fun i => if coord p i.1 < (i.2:ℝ) then 1 else 0

lemma code_meas : Measurable code := by
  refine Measurable.of_eval fun i => ?_
  exact Measurable.ite (measurableSet_lt (coord_meas _) measurable_const)
    measurable_const measurable_const

lemma coord_le (h : code p = code q) (i) : coord p i ≤ coord q i := by
  by_contra! hs
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hs
  have ht := congrFun h (i,r)
  simp [code,hr,not_lt.mpr hr'.le] at ht

lemma code_embedding : MeasurableEmbedding code := by
  apply code_meas.measurableEmbedding
  intro p q he
  have h i := (coord_le he i).antisymm (coord_le he.symm i)
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

def rectangle (t : ℚ) (i : Questions) : Set Mark :=
  {p | p.1 ∈ Ioc 0 (t:ℝ) ∧ (i.2:ℝ) ≤ coord p i.1}

lemma rectangle_meas (t i) : MeasurableSet (rectangle t i) :=
  (measurable_fst measurableSet_Ioc).inter (measurableSet_le measurable_const (coord_meas _))

def scans (D : Set Mark) (m : Measure Mark) : Counts := fun t i => m (D ∩ rectangle t i)

lemma scans_meas (hD : MeasurableSet D) : Measurable (scans D) :=
  Measurable.of_eval fun t => Measurable.of_eval fun i =>
    Measure.measurable_coe (hD.inter (rectangle_meas t i))

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.coord_meas
#print axioms Manuscript.Details.FindMark.code_meas
#print axioms Manuscript.Details.FindMark.coord_le
#print axioms Manuscript.Details.FindMark.code_embedding
#print axioms Manuscript.Details.FindMark.rectangle_meas
#print axioms Manuscript.Details.FindMark.scans_meas

