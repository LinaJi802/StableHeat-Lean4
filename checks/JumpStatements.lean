import checks.JumpDefinitions

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders

def PointwiseEstimate (a : ℝ) : Prop :=
  ∀ δ > 0, ∀ L ≥ 1, ∀ h > 0, ∀ f g, Slice f → Slice g → ∀ x,
    let A := total h x f g
    Integrable (markTerm a δ L h x f g) ((volume : Measure ℝ).prod (levy a)) ∧
    Integrable (mainTerm a δ L h x f g) ∧
    compensator a δ L h x f g ≤ 512*scalar a δ L h x f g +
      512*((√(2*π))⁻¹)^(a-1) * h^((1-a)/2) *
        (A * (slope δ L A ^ a * width δ L A ^ (1-a) + slope δ L A * (L*δ+A)^(1-a)))

def errorTerm (a δ w : ℝ) := min w (δ^a * w^(1-a))

def highSum (a δ L h x : ℝ) (f g : ℝ → ℝ) :=
  if L*δ ≤ total h x f g then ∫ y, heat h (x-y) * errorTerm a δ (f y+g y) else 0

open scoped Classical in
def lowSum (a δ L h x : ℝ) (f g : ℝ → ℝ) :=
  let A := total h x f g
  let D := diff h x f g
  if A = 0 then 0 else
    if A ≤ L*δ then
      ∫ y, if |D| < A/2 ∨ D * (f y-g y) ≤ 0 then mainTerm a δ L h x f g y else 0
    else 0

end Remainders
open Remainders

/-- Lemma 2.10 with explicit pointwise constants and absolute integrability.
The averaged bound also holds when Lδ exceeds one. -/
def Lemma210 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, PointwiseEstimate a ∧
  ∀ μ : State, ∀ τ > 0, ∀ T > τ,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X u₀ → Solution a P 𝓕 N μ Y v →
    ∃ C > 0, ∀ δ > 0, ∀ L ≥ 1, ∀ h > 0, h^gamma a ≤ δ →
      Integrable (atSite u₀ v (compensator a δ L h)) (averageMeasure P τ T) ∧
      Integrable (atSite u₀ v (scalar a δ L h)) (averageMeasure P τ T) ∧
      bracket P τ T u₀ v (compensator a δ L h) ≤
        512*bracket P τ T u₀ v (scalar a δ L h) +
          C*h^((1-a)/2)*(δ^(2+rate a-a)*L^(1+rate a-a))

/-- Lemma 2.11, including a constant 256 independent of L. -/
def Lemma211 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2,
  (∀ δ > 0, ∀ L ≥ 1, ∀ A ≥ L*δ, ∀ D : ℝ, ∀ u ≥ 0, ∀ v ≥ 0,
    coefficient a δ L D A u v ≤
      256 * δ^(1-a) * (gap δ L D A (u-v) (u+v) + errorTerm a δ (u+v))) ∧
  ∀ μ : State, ∀ τ > 0, ∀ T > τ,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X u₀ → Solution a P 𝓕 N μ Y v →
    ∃ C > 0, ∀ δ > 0, ∀ L ≥ 1, ∀ h > 0, h^gamma a ≤ δ →
      Integrable (atSite u₀ v (highSum a δ L h)) (averageMeasure P τ T) ∧
      bracket P τ T u₀ v (highSum a δ L h) ≤ C*(δ^(1+rate a)*L^(1+rate a-a))

/-- Lemma 2.12. The value δ = H^γ is fixed throughout each h-integral. -/
def Lemma212 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, 1 ≤ Λ a → ∀ μ : State, ∀ τ > 0, ∀ T > τ,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X u₀ → Solution a P 𝓕 N μ Y v →
    ∀ L ≥ 1, Tendsto (fun H : ℝ =>
      (∫ h in Ioc 0 H, bracket P τ T u₀ v (lowSum a (H^gamma a) L h))/H)
        (𝓝[>] 0) (𝓝 0)

end Manuscript

#print axioms Manuscript.Lemma210
#print axioms Manuscript.Lemma211
#print axioms Manuscript.Lemma212

