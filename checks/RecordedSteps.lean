import checks.GapStates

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
variable {n k i j : ℕ} {E : Type*} [MeasurableSpace E] {V : E → State}
  {W : E → World} {L : E → ℝ × State} {σ δ : E → ℝ}

/-- Each scan uses only the current time, the current measure and counts
    of the original point measure. Zero is a sentinel for no next mark. -/
def stepData (a d : ℝ) (F : Set Mark) (w : World) (z : ℝ × State) : ℝ × State :=
  let p := nextPoint a d F z.1 z.2 w
  if z.1 < p.1 then (p.1,afterPoint a d z.1 z.2 p) else z

def cursor (a d : ℝ) (F : Set Mark) (μ : State) (w : World) : ℕ → ℝ × State :=
  Nat.rec (motive := fun _ => ℝ × State) (0,μ) (fun _ => stepData a d F w)

def entry (a d : ℝ) (F : Set Mark) (μ : State) (w : World) (n : ℕ) :=
  let z := cursor a d F μ w n
  nextPoint a d F z.1 z.2 w

abbrev clock (a d : ℝ) (F : Set Mark) (μ : State) (w : World) (n : ℕ) :=
  (cursor a d F μ w n).1

lemma stepData_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hw : Measurable W) (hl : Measurable L) :
    Measurable (fun e => stepData a (δ e) F (W e) (L e)) := by
  have hz := nextPoint_meas a hδ hf hl.fst hl.snd hw
  exact Measurable.ite (measurableSet_lt hl.fst hz.fst)
    (hz.fst.prodMk (afterPoint_meas _ hδ hl.fst hl.snd hz)) hl

lemma cursor_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W) (n) :
    Measurable (fun e => cursor a (δ e) F (V e) (W e) n) := by
  induction n with
  | zero => exact measurable_const.prodMk hv
  | succ n ih => exact stepData_meas _ hδ hf hw ih

lemma entry_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W) (n) :
    Measurable (fun e => entry a (δ e) F (V e) (W e) n) :=
  nextPoint_meas a hδ hf (cursor_meas _ hδ hf hv hw n).fst (cursor_meas _ hδ hf hv hw n).snd hw

lemma cursor_next (he : clock a d F μ ω n < (entry a d F μ ω n).1) :
    cursor a d F μ ω (n+1) = ((entry a d F μ ω n).1,
      afterPoint a d (clock a d F μ ω n) (cursor a d F μ ω n).2 (entry a d F μ ω n)) :=
  ite_eq_left he

lemma cursor_done (he : (entry a d F μ ω n).1 ≤ clock a d F μ ω n) :
    cursor a d F μ ω (n+1) = cursor a d F μ ω n := ite_eq_right he.not_gt

lemma clock_mono (a d F μ ω) : Monotone (clock a d F μ ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases lt_or_ge (clock a d F μ ω n) (entry a d F μ ω n).1 with h|h
  · exact h.le.trans_eq (congrArg Prod.fst (cursor_next h)).symm
  exact (congrArg Prod.fst (cursor_done h)).symm.le

lemma clock_nonneg (a d F μ ω n) : 0 ≤ clock a d F μ ω n :=
  (clock_mono _ _ _ _ _) (Nat.zero_le _)

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.stepData_meas
#print axioms Manuscript.Details.FindMark.cursor_meas
#print axioms Manuscript.Details.FindMark.entry_meas
#print axioms Manuscript.Details.FindMark.cursor_next
#print axioms Manuscript.Details.FindMark.cursor_done
#print axioms Manuscript.Details.FindMark.clock_mono
#print axioms Manuscript.Details.FindMark.clock_nonneg

