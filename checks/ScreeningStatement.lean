import checks.MixingStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales

def grid (j : ℕ) := (1/2:ℝ)^j

def scaledMass (a x : ℝ) (ν : State) (j : ℕ) :=
  grid j ^ (-power a) * ∫ y, exp (-(y-x)^2 / (64*grid j)) ∂(ν : Measure ℝ)

def prefixSum (a L x : ℝ) (ν : State) (k : ℕ) :=
  ∑ i ∈ Finset.range k, (1 - exp (-(L * scaledMass a x ν (i+1))))

def screen (a L x η C₀ : ℝ) (J : ℕ) (ν : State) : Prop :=
  ∀ k ∈ Icc 1 J, prefixSum a L x ν k ≤ η*k+C₀

def total (ν : State) := ∫ _ : ℝ, (1:ℝ) ∂(ν : Measure ℝ)

def event (a L x η c₁ c₂ c₃ C₀ : ℝ) (J : ℕ) : Set (State × ℝ) :=
  {z | grid J ^ (-gamma a)*z.2 ∈ Icc c₁ c₂ ∧ total z.1 ≤ c₃ ∧ screen a L x η C₀ J z.1}

end Scales
open Scales

def Proposition34 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State, μ ≠ 0 → ∀ η > 0,
  ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ c > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ C₀ > 0,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X v →
    ∀ᵐ z ∂spaceTime, box z → ∀ J : ℕ, c * grid J ^ rho a ≤
      P.real {w | (X z.1.toNNReal w,v z.1.toNNReal w z.2) ∈ event a L z.2 η c₁ c₂ c₃ C₀ J}

end Manuscript

#print axioms Manuscript.Scales.prefixSum
#print axioms Manuscript.Scales.event
#print axioms Manuscript.Proposition34

