import checks.NoSkippedMark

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

open scoped Classical

def stopHere (a d : ℝ) (F : Set Mark) (μ : State) (w : World) (t : ℝ) (n : ℕ) :=
  (entry a d F μ w n).1 ≤ clock a d F μ w n ∨ t ≤ (entry a d F μ w n).1

lemma fallback (f : ℕ → Prop) : ∃ n, f n ∨ ¬∃ k, f k := by
  by_cases he : ∃ k, f k
  · obtain ⟨k,hk⟩ := he
    exact ⟨k,Or.inl hk⟩
  exact ⟨0,Or.inr he⟩

def lookup (a d : ℝ) (F : Set Mark) (μ : State) (w : World) (t : ℝ) :=
  Nat.find (fallback (stopHere a d F μ w t))

lemma stopHere_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W)
    (ht : Measurable σ) (n) : MeasurableSet {e | stopHere a (δ e) F (V e) (W e) (σ e) n} := by
  have he := (entry_meas a hδ hf hv hw n).fst
  exact (measurableSet_le he (cursor_meas _ hδ hf hv hw n).fst).union (measurableSet_le ht he)

lemma lookup_meas (a) (hδ : Measurable δ) (hf : MeasurableSet F) (hv : Measurable V) (hw : Measurable W)
    (ht : Measurable σ) : Measurable (fun e => lookup a (δ e) F (V e) (W e) (σ e)) := by
  apply measurable_find (fun e => fallback (stopHere a (δ e) F (V e) (W e) (σ e)))
  intro n
  have hh : MeasurableSet {e | ∃ k, stopHere a (δ e) F (V e) (W e) (σ e) k} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion (stopHere_meas a hδ hf hv hw ht)
  exact (stopHere_meas a hδ hf hv hw ht n).union hh.compl

lemma Run.hit (H : Run a d F μ ω) (t) : stopHere a d F μ ω t (lookup a d F μ ω t) :=
  (Nat.find_spec (fallback _)).resolve_right (not_not.mpr (H.terminates t))

lemma lookup_before (hi : i < lookup a d F μ ω t) :
    clock a d F μ ω i < (entry a d F μ ω i).1 ∧ (entry a d F μ ω i).1 < t := by
  have hn : ¬stopHere a d F μ ω t i :=
    fun h => Nat.find_min (fallback (stopHere a d F μ ω t)) hi (Or.inl h)
  simpa only [stopHere,not_or,not_le] using hn

lemma lookup_start (a d F μ ω) (ht : 0 < t) : clock a d F μ ω (lookup a d F μ ω t) < t := by
  generalize he : lookup a d F μ ω t = n
  cases n with
  | zero => exact ht
  | succ n =>
    obtain ⟨hi,hj⟩ := lookup_before (show n < lookup a d F μ ω t from he.symm ▸ Nat.lt_succ_self n)
    exact lt_of_eq_of_lt (congrArg Prod.fst (cursor_next hi)) hj

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.fallback
#print axioms Manuscript.Details.FindMark.stopHere_meas
#print axioms Manuscript.Details.FindMark.lookup_meas
#print axioms Manuscript.Details.FindMark.Run.hit
#print axioms Manuscript.Details.FindMark.lookup_before
#print axioms Manuscript.Details.FindMark.lookup_start

