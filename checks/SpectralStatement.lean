import checks.ComparisonStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

def power (a : ℝ) := 1/(a-1)
def gamma (a : ℝ) := power a - 1/2
def rho (a : ℝ) := Λ a + 1/2 - power a
def rate (a : ℝ) := 2*(a-1)*rho a/(3-a)

def Point (a L : ℝ) (V : Field) : Prop :=
  Mild a (fun t x => L * heat t x) V

open scoped ContDiff in
def UnitVector (g v : ℝ → ℝ) : Prop :=
  MemLp g 2 (gaussianReal 0 1) ∧ MemLp v 2 (gaussianReal 0 1) ∧
  (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, deriv φ x * g x) = -(∫ x, φ x * v x)) ∧
  (∫ x, g x ^ 2 ∂gaussianReal 0 1) = 1

def potential (a : ℝ) (F : ℝ → ℝ) (x : ℝ) := a * F x ^ (a-1)

def energy (a : ℝ) (F g v : ℝ → ℝ) :=
  ∫ x, 1/2 * |v x| ^ 2 + potential a F x * g x ^ 2 ∂gaussianReal 0 1

def LowestSimple (a : ℝ) (F : ℝ → ℝ) : Prop :=
  IsLeast (energies a) (Λ a) ∧
  ∃ g v, UnitVector g v ∧ energy a F g v = Λ a ∧ (∀ x, 0 < g x) ∧
    (∀ x, HasDerivAt g (v x) x ∧ HasDerivAt v (x*v x + 2*(potential a F x-Λ a)*g x) x) ∧
    ∀ f w, UnitVector f w → energy a F f w = Λ a →
      ∃ c : ℝ, f =ᵐ[gaussianReal 0 1] (fun x => c*g x)

/-- Proposition 2.3, with the Gaussian weak-derivative definition of the lowest eigenvalue. -/
def Proposition23 : Prop :=
  ContinuousOn Λ (Ioo (1:ℝ) 2) ∧ StrictAntiOn Λ (Ioo (1:ℝ) 2) ∧
  ∀ a ∈ Ioo (1:ℝ) 2, ∃ (V : ℝ → Field) (F : ℝ → ℝ),
    (∀ L ≥ 0, Point a L (V L) ∧ FiniteTerms a (V L) ∧
      ∀ U, Point a L U → ∀ t > 0, U t = V L t) ∧
    (∀ L ≥ 0, ∀ t > 0, ∀ x, V L t x = t^(-power a)*V (L*t^gamma a) 1 (x/√t)) ∧
    (∀ x, Tendsto (fun L => V L 1 x) atTop (𝓝 (F x))) ∧
    Profile a F ∧ (∀ f, Profile a f → f = F) ∧
    (∀ x, 0 < F x) ∧ Function.Even F ∧ AntitoneOn F (Ici 0) ∧ ContDiff ℝ 2 F ∧
    (∀ x, gamma a ^ power a * exp (-(x^2)/2) ≤ F x) ∧
    (∀ d ∈ Ioo (1/4:ℝ) (1/2), ∃ C > 0, ∀ x, F x ≤ C*exp (-d*x^2)) ∧
    (∀ x, 1/2 * (deriv (deriv F) x + x*deriv F x) + F x/(a-1) = F x ^ a) ∧
    LowestSimple a F ∧
    (0 < rho a ∧ rho a < 1/2 ∧ 0 < rate a ∧ rate a < (a-1)/(3-a) ∧ (a-1)/(3-a) < a-1) ∧
    ∀ d < (1/2:ℝ), ∃ C > 0, ∀ L > 0, ∀ x,
      0 ≤ F x - V L 1 x ∧ F x - V L 1 x ≤ C * L ^ (-rate a) * exp (-d*x^2)

end Manuscript

#print axioms Manuscript.Proposition23

