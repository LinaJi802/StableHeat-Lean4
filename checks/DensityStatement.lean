import checks.SpectralStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/- Estimates uniform over all driving noises and all laws.
The time range is [τ,∞). The bounds imply the versions on [τ,T].
In both inequalities we can also drop the restrictions h ≤ 1 and b ≤ 1. -/

def spaceTime := (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)

def smooth {Ω : Type*} (X : Path Ω) (s h y : ℝ) (w : Ω) :=
  heatMeasure (X s.toNNReal w : Measure ℝ) h y

def Lemma25 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State, ∀ τ > 0, ∃ C > 0,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X v →
    ∀ᵐ z ∂spaceTime, τ ≤ z.1 → ∀ b > 0,
      P.real {w | 0 < v z.1.toNNReal w z.2 ∧ v z.1.toNNReal w z.2 ≤ b} ≤ C*b^rate a

def MomentBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Path Ω)
    (a c C s h b x : ℝ) (U : Ω → ℝ) : Prop :=
  Integrable (fun w => exp (-(U w/b)) * smooth X s (c*h) x w) P ∧
    (∫ w, exp (-(U w/b)) * smooth X s (c*h) x w ∂P) ≤ C*b^(1+rate a)

def Lemma26 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State, ∀ τ > 0,
  (∀ c > 0, ∀ J : ℝ, ∃ C > 0,
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
      IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X v →
      (∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^gamma a, ∀ x y, |x-y| ≤ J*√h →
        ∀ η ∈ Ioc (0:ℝ) h, MomentBound P X a c C s h b x (smooth X s η y)) ∧
      (∀ᵐ z ∂spaceTime, τ ≤ z.1 → ∀ h > 0, ∀ b ≥ h^gamma a, ∀ x, |x-z.2| ≤ J*√h →
        MomentBound P X a c C z.1 h b x (fun w => v z.1.toNNReal w z.2))) ∧
  ∃ C > 0,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X v →
    ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^gamma a), ∀ x,
      P.real {w | smooth X s h x w ∈ Ioc (b/2) b} ≤
        C*(h^rho a*(1+log (h^gamma a/b))^(Λ a+1/2))

def Proposition27 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, 1 ≤ Λ a → ∀ μ : State, Unique.{u} a μ

def Proposition214 : Prop := 1 < Λ 1.91668358684080516 ∧ Λ 1.91668358684080517 < 1

end Manuscript

#print axioms Manuscript.Lemma25
#print axioms Manuscript.Lemma26
#print axioms Manuscript.Proposition27
#print axioms Manuscript.Proposition214

