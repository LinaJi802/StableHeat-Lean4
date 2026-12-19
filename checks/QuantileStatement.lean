import checks.SelectionScore

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open Scales

def area := Icc (1:ℝ) 2 ×ˢ Icc (-1/4:ℝ) (1/4)
def radius (a : ℝ) (J : ℕ) := grid J ^ (3/(2*a))
def band (a : ℝ) (J : ℕ) := Ico (radius a J) (2 * radius a J)
def inBox (a : ℝ) (J : ℕ) (p : Mark) :=
  (p.1,p.2.1) ∈ area ∧ p.2.2 ∈ Icc (radius a J) (2 * radius a J)

def rank (a : ℝ) (J : ℕ) (z : ℝ) :=
  (1 - (z / radius a J)^(-a)) / (1 - (2:ℝ)^(-a))

def quantile (a : ℝ) (J : ℕ) (w : ℝ) :=
  radius a J * (1 - (1 - (2:ℝ)^(-a))*w)^(-a)⁻¹

def firstHalf (w : ℝ) := if w < 1/2 then w else w - 1/2

def lo (a : ℝ) (J : ℕ) (z : ℝ) :=
  quantile a J (firstHalf (rank a J z))

def hi (a : ℝ) (J : ℕ) (z : ℝ) :=
  quantile a J (firstHalf (rank a J z) + 1/2)

def jump (a d v z : ℝ) := max (v^(1/a)*z - d) 0
def credit (a : ℝ) (J : ℕ) (v z : ℝ) := v^(1/a)*(hi a J z - lo a J z)

def massAt (F : Cutoff.Construction) (a d : ℝ) (μ : State) (J : ℕ)
    (n : Measure Mark) (p : Mark) :=
  credit a J (F.density d μ n p.1 p.2.1) p.2.2

def QuantileSpec (a : ℝ) (J : ℕ) :=
  (∀ z ∈ band a J, rank a J z ∈ Ico (0:ℝ) 1 ∧ quantile a J (rank a J z) = z ∧
    firstHalf (rank a J z) ∈ Ico (0:ℝ) (1/2) ∧ lo a J z < hi a J z ∧
    (z = lo a J z ∨ z = hi a J z)) ∧
  (∀ w ∈ Ico (0:ℝ) 1, quantile a J w ∈ band a J ∧ rank a J (quantile a J w) = w)

end Marks

end Manuscript

#print axioms Manuscript.Marks.rank
#print axioms Manuscript.Marks.quantile
#print axioms Manuscript.Marks.credit
#print axioms Manuscript.Marks.massAt
#print axioms Manuscript.Marks.QuantileSpec

