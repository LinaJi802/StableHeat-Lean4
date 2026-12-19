import checks.GapStatement
import Mathlib.Probability.Moments.Covariance

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales

def test (b L : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ y, 0 ≤ f y ∧ f y ≤ L * exp (-b*y^2)

def box (z : ℝ × ℝ) : Prop := z.1 ∈ Icc (1:ℝ) 2 ∧ |z.2| ≤ 1/4

def A (a ε u : ℝ) := (ε^(-gamma a)*u) * exp (-(ε^(-gamma a)*u))

def exponential (a x h : ℝ) (f : ℝ → ℝ) (ν : State) :=
  exp (-(∫ y, h^(-power a) * f ((y-x)/√h) ∂(ν : Measure ℝ)))

variable {Ω : Type*} [MeasurableSpace Ω]

def star (P : Measure Ω) (a ε : ℝ) (U : Ω → ℝ) :=
  P.withDensity (fun w => ENNReal.ofReal (A a ε (U w) / ∫ t, A a ε (U t) ∂P))

def Bounds (P : Measure Ω) (a b c C x ε : ℝ) (X : Ω → State) (U : Ω → ℝ) : Prop :=
  let Z := fun h f w => exponential a x h f (X w)
  let Q := star P a ε U
  (∫ w, A a ε (U w) ∂P) ∈ Icc (c * ε^rho a) (C * ε^rho a) ∧
  IsProbabilityMeasure Q ∧
  (∀ h ∈ Icc ε 1, ∀ L ∈ Ioc (0:ℝ) 1, ∀ f, test b L f →
    (∫ w, 1 - Z h f w ∂Q) ≤ C*L^(a-1)) ∧
  (∀ h l, ε ≤ h → h ≤ l → l ≤ 1 → ∀ f g, test b 1 f → test b 1 g →
    |ProbabilityTheory.covariance (Z h f) (Z l g) Q| ≤ C*(h/l)^omega a)

end Scales
open Scales

def Proposition32 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, SharpGap a ∧ ∀ μ : State, μ ≠ 0 →
    ∀ b > 0, ∃ c > 0, ∃ C > 0,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X v →
    ∀ᵐ z ∂spaceTime, box z → ∀ ε ∈ Ioc (0:ℝ) 1,
      Bounds P a b c C z.2 ε (X z.1.toNNReal) (fun w => v z.1.toNNReal w z.2)

end Manuscript

#print axioms Manuscript.Scales.star
#print axioms Manuscript.Scales.Bounds
#print axioms Manuscript.Proposition32

