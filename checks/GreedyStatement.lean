import checks.BandLawStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open Scales

abbrev Coins := ℕ → ℝ
def uniform : Measure ℝ := volume.restrict (Ioo 0 1)
instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ioo]

def coins : Measure Coins := Measure.infinitePi (fun _ : ℕ => uniform)
instance coins_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance

def ListOfPoints (a : ℝ) (J : ℕ) (n : Measure Mark) (S : Finset Mark) : Prop :=
  (∀ p, p ∈ S ↔ inBox a J p ∧ n {p} = 1) ∧
  (∀ p ∈ S, p.2.2 < 2*radius a J) ∧
  ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q

def distance (p q : Mark) := max (√|q.1-p.1|) |q.2.1-p.2.1|

def position (S : Finset Mark) (p : Mark) := (S.filter fun q => q.1 < p.1).card

def fees (B weight : ℝ) (A : Finset Mark) (p : Mark) :=
  ∑ q ∈ A with q.1 < p.1, weight * distance q p ^ (-B)

def Greedy (B K weight : ℝ) (propose : Mark → Prop) (S A : Finset Mark) : Prop :=
  A ⊆ S ∧ ∀ p ∈ S, p ∈ A ↔ propose p ∧ fees B weight A p ≤ K

def Neighbors (B K weight : ℝ) (A : Finset Mark) : Prop :=
  ∀ p ∈ A, ∀ R > 0,
    (∑ _q ∈ A.filter (fun q => p.1 < q.1 ∧ distance p q ≤ R), weight) ≤ K*(2*R)^B

def proposed (F : Cutoff.Construction) (a η L : ℝ) (H : Levels) (J : ℕ) (D : Set State)
    (d : ℝ) (μ : State) (n : Measure Mark) (u : Coins) (S : Finset Mark) (p : Mark) :=
  u (position S p) < grid J ^ (1-Λ a) * score F a η L H J D d μ n p.1 p.2.1

def Chosen (F : Cutoff.Construction) (a B K η L : ℝ) (H : Levels) (J : ℕ) (D : Set State)
    (d : ℝ) (μ : State) (n : Measure Mark) (u : Coins) (S A : Finset Mark) :=
  Greedy B K (grid J ^ power a) (proposed F a η L H J D d μ n u S) S A

/-- A pathwise assertion, with no exceptional histories or radii. -/
def Pathwise (a B K : ℝ) (J : ℕ) : Prop :=
  ∀ S : Finset Mark, (∀ p ∈ S, (p.1,p.2.1) ∈ area) →
    (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) →
    ∀ propose, (∃! A, Greedy B K (grid J ^ power a) propose S A) ∧
      ∀ A, Greedy B K (grid J ^ power a) propose S A → Neighbors B K (grid J ^ power a) A

end Marks

end Manuscript

#print axioms Manuscript.Marks.coins
#print axioms Manuscript.Marks.ListOfPoints
#print axioms Manuscript.Marks.Greedy
#print axioms Manuscript.Marks.Neighbors
#print axioms Manuscript.Marks.Chosen
#print axioms Manuscript.Marks.Pathwise

