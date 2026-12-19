import checks.MassExpectation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open Scales

def Trigger (a η L : ℝ) (H : Levels) (J : ℕ) (D : Set State) (ν : State)
    (x v z : ℝ) : Prop :=
  |x| ≤ 1/4 ∧ z ∈ band a J ∧ 0 < grade a η L H J D x ν v

def JumpBounds (a d cLo cHi : ℝ) (J : ℕ) (v z : ℝ) : Prop :=
  0 < v ∧ credit a J v z ∈ Icc (cLo * grid J ^ power a) (cHi * grid J ^ power a) ∧
    jump a d v (lo a J z) ∈ Icc 0 (cHi * grid J ^ power a) ∧
    jump a d v (hi a J z) - jump a d v (lo a J z) = credit a J v z

/-- The closed band is used to list the points. Almost surely all marks
lie strictly below its upper endpoint, as recorded in ListOfPoints. -/
def Acceptance (F : Cutoff.Construction) (a B K η L : ℝ) (H : Levels) (J : ℕ)
    (D : Set State) (d : ℝ) (μ : State) : Prop :=
  ∀ n (u : Coins) S A, ListOfPoints a J n S → (∀ i, u i ∈ Ioo (0:ℝ) 1) →
    Chosen F a B K η L H J D d μ n u S A →
    Neighbors B K (grid J ^ power a) A ∧
    ∀ p ∈ A, Trigger a η L H J D (before F d μ n p.1) p.2.1
      (F.density d μ n p.1 p.2.1) p.2.2

def PackingAt (F : Cutoff.Construction) (a B K η L : ℝ) (H : Levels) (J : ℕ)
    (D : Set State) (d : ℝ) (μ : State) (b c cLo cHi : ℝ) : Prop :=
  0 < d ∧ Expected.{u} F a B K η L H J D d μ b c ∧ Acceptance F a B K η L H J D d μ ∧
    ∀ ν x v z, Trigger a η L H J D ν x v z → JumpBounds a d cLo cHi J v z

def Tests (a B K η : ℝ) (H : Levels) (J : ℕ) (D : Set State) : Prop :=
  scoreSpec H η J ∧ BandLaw a J ∧ IsCompact D ∧ Pathwise a B K J

def Packing (F : Cutoff.Construction) (a B K η L : ℝ) (H : Levels)
    (μ : State) (b c cLo cHi : ℝ) : Prop :=
  ∀ J, ∃ D, Tests a B K η H J D ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), PackingAt.{u} F a B K η L H J D d μ b c cLo cHi

end Marks
open Marks

/-- The conclusions in fact hold at every depth, with the small-cutoff
threshold allowed to depend on the depth. -/
def Lemma35 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, Λ a < 1 → ∃ F, Regular.{u} a F ∧
    ∀ μ : State, μ ≠ 0 → ∀ B ∈ Ioo (2*power a) (3-2*rho a), ∀ η > 0,
      ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ K > 0, ∃ c > 0, ∃ b > 0, ∃ cLo > 0, ∃ cHi > 0, ∃ H,
        Packing.{u} F a B K η L H μ b c cLo cHi

end Manuscript

#print axioms Manuscript.Marks.Trigger
#print axioms Manuscript.Marks.Acceptance
#print axioms Manuscript.Marks.PackingAt
#print axioms Manuscript.Marks.Packing
#print axioms Manuscript.Lemma35

