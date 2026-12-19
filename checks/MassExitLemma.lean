import checks.BackwardPair
import checks.GuardCut

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} {X Y : SPDE.Path Ω} {r s T : ℝ} {n : ℕ} {w : Ω}

def jointMass (X Y : SPDE.Path Ω) (t : ℝ) (w : Ω) :=
  mass (X t w) + mass (Y t w)

def exceed (X Y : SPDE.Path Ω) (n : ℕ) (w : Ω) : Set (WithTop ℝ) :=
  {t | ∃ s : ℝ, t = s ∧ 0 ≤ s ∧ (n:ℝ) < jointMass X Y s w}

/-- ∞ when the level is never exceeded. -/
def massExit (X Y : SPDE.Path Ω) (n : ℕ) (w : Ω) : WithTop ℝ :=
  sInf (exceed X Y n w)

def exceededQ (X Y : SPDE.Path Ω) (n : ℕ) (w : Ω) : Set (WithTop ℝ) :=
  {t | ∃ q : ℚ, t = ((q:ℝ) : WithTop ℝ) ∧ 0 ≤ (q:ℝ) ∧ (n:ℝ) < jointMass X Y q w}

/-- Adapted version, equal to the full hitting time on every càdlàg path. -/
def massTime (X Y : SPDE.Path Ω) (n : ℕ) (w : Ω) : WithTop ℝ :=
  sInf (exceededQ X Y n w)

lemma inf_lower {S : Set (WithTop ℝ)} {a : WithTop ℝ} (h : ∀ t ∈ S, a ≤ t) :
    a ≤ sInf S := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,WithTop.sInf_empty]; exact le_top
  exact le_csInf he h

lemma inf_strict {S : Set (WithTop ℝ)} (hb : BddBelow S) :
    sInf S < (r : WithTop ℝ) ↔ ∃ t ∈ S, t < r := by
  refine ⟨fun h => ?_,?_⟩
  · by_contra! hn
    exact h.not_ge (inf_lower hn)
  rintro ⟨t,ht,hl⟩
  exact lt_of_le_of_lt (csInf_le hb ht) hl

lemma exceed_lower (X Y : SPDE.Path Ω) (n : ℕ) (w : Ω) :
    BddBelow (exceed X Y n w) := by
  refine ⟨((0:ℝ) : WithTop ℝ),?_⟩
  rintro _ ⟨s,rfl,hs,_⟩
  exact WithTop.coe_le_coe.mpr hs

lemma rational_included (X Y : SPDE.Path Ω) (n : ℕ) (w : Ω) :
    exceededQ X Y n w ⊆ exceed X Y n w := by
  rintro _ ⟨q,rfl,hq,h⟩
  exact ⟨q,rfl,hq,h⟩

lemma rational_lower (X Y : SPDE.Path Ω) (n : ℕ) (w : Ω) :
    BddBelow (exceededQ X Y n w) := (exceed_lower X Y n w).mono (rational_included _ _ _ _)

lemma exit_mono (X Y : SPDE.Path Ω) (w : Ω) :
    Monotone (fun n => massTime X Y n w) := by
  intro n m h
  apply inf_lower
  rintro _ ⟨q,rfl,hq,hx⟩
  exact csInf_le (rational_lower X Y n w)
    ⟨q,rfl,hq,lt_of_le_of_lt (Nat.cast_le.mpr h) hx⟩

lemma exit_lt (X Y : SPDE.Path Ω) (n : ℕ) (r : ℝ) :
    {w | massTime X Y n w < r} =
      ⋃ q : ℚ, ⋃ (_ : (q:ℝ) ∈ Ico 0 r), {w | (n:ℝ) < jointMass X Y q w} := by
  ext w
  simp only [mem_ofPred_eq,mem_iUnion,massTime,inf_strict (rational_lower X Y n w)]
  constructor
  · rintro ⟨_,⟨q,rfl,hq,hh⟩,hr⟩
    exact ⟨q,⟨hq,WithTop.coe_lt_coe.mp hr⟩,hh⟩
  rintro ⟨q,hq,hh⟩
  exact ⟨_,⟨q,rfl,hq.1,hh⟩, WithTop.coe_lt_coe.mpr hq.2⟩

end Details

end Manuscript

#print axioms Manuscript.Details.exit_mono
#print axioms Manuscript.Details.exit_lt

