import checks.PackingStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open Scales Ordered

/-- The initial history is fixed. For the two continuations one may
supply *any* fresh noise of the prescribed law, but it must be shared. -/
def Future (F : Cutoff.Construction) (a d β cStar : ℝ) (J : ℕ)
    (X₀ Y₀ : State) (r : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N →
    let X := F.process N X₀ d
    let Y := F.process N Y₀ d
    let Q := sizeBias P X Y r
    let good := fun w => ∀ s ∈ Icc (0:ℝ) (1-grid J),
      cStar*(grid J+s)^β ≤ difference X Y s w
    Cutoff.Equation a d P 𝓕 N X₀ X (F.field N X₀ d) ∧
    Cutoff.Equation a d P 𝓕 N Y₀ Y (F.field N Y₀ d) ∧
    (∀ᵐ w ∂P, ∀ s, (Y s w : Measure ℝ) ≤ X s w) ∧
    IsProbabilityMeasure Q ∧ Q.real {w | ¬good w} ≤ 1/5 ∧ 4/5 ≤ Q.real {w | good w}

/-- Position x is kept in the original coordinate system. The initial
difference is a point mass at x, and both jumps use that same position. -/
def Continuation (F : Cutoff.Construction) (a d β cStar : ℝ) (J : ℕ)
    (ν : State) (x v z : ℝ) : Prop :=
  let r := credit a J v z
  0 < r ∧ ∃ X₀ Y₀ : State,
    (X₀ : Measure ℝ) = (ν : Measure ℝ) + ENNReal.ofReal (jump a d v (hi a J z)) • Measure.dirac x ∧
    (Y₀ : Measure ℝ) = (ν : Measure ℝ) + ENNReal.ofReal (jump a d v (lo a J z)) • Measure.dirac x ∧
    (X₀ : Measure ℝ) = (Y₀ : Measure ℝ) + ENNReal.ofReal r • Measure.dirac x ∧
    amount X₀ - amount Y₀ = r ∧ Future.{u} F a d β cStar J X₀ Y₀ r

/-- Every positive-score configuration in the mark band is covered,
whether or not it ultimately wins the random and geometric tests. -/
def Envelope (F : Cutoff.Construction) (a d η L β cStar : ℝ)
    (H : Levels) (J : ℕ) (D : Set State) : Prop :=
  ∀ ν x v z, Trigger a η L H J D ν x v z → Continuation.{u} F a d β cStar J ν x v z

def AllAccepted (F : Cutoff.Construction) (a B K η L : ℝ) (H : Levels) (J : ℕ)
    (D : Set State) (d : ℝ) (μ : State) (β cStar : ℝ) : Prop :=
  ∀ n (u : Coins) S A, ListOfPoints a J n S → (∀ i, u i ∈ Ioo (0:ℝ) 1) →
    Chosen F a B K η L H J D d μ n u S A →
    ∀ p ∈ A, Continuation.{u} F a d β cStar J (before F d μ n p.1) p.2.1
      (F.density d μ n p.1 p.2.1) p.2.2

def Successful (F : Cutoff.Construction) (a B K η L : ℝ) (H : Levels)
    (μ : State) (b c cLo cHi β cStar : ℝ) : Prop :=
  ∀ J, ∃ D, Tests a B K η H J D ∧
    ∀ᶠ d in 𝓝[>] (0:ℝ), PackingAt.{u} F a B K η L H J D d μ b c cLo cHi ∧
      Envelope.{u} F a d η L β cStar H J D ∧ AllAccepted.{u} F a B K η L H J D d μ β cStar

end Marks
open Marks

def Proposition43 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, Λ a < 1 → ∃ F, Regular.{u} a F ∧
    ∀ μ : State, μ ≠ 0 → ∀ B ∈ Ioo (2*power a) (3-2*rho a), ∀ β > power a,
      ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ),
        ∃ K > 0, ∃ c > 0, ∃ b > 0, ∃ cLo > 0, ∃ cHi > 0, ∃ cStar > 0, ∃ H,
          Successful.{u} F a B K η L H μ b c cLo cHi β cStar

end Manuscript

#print axioms Manuscript.Marks.Future
#print axioms Manuscript.Marks.Continuation
#print axioms Manuscript.Marks.Envelope
#print axioms Manuscript.Marks.AllAccepted
#print axioms Manuscript.Marks.Successful
#print axioms Manuscript.Proposition43

