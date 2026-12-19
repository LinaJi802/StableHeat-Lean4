import checks.JumpDefinitions

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders

def timeWeight (T r x : ℝ) :=
  heatFunction (fun y => exp (-√(1+y^2))) (T+1-r) x

variable {Ω : Type*} [MeasurableSpace Ω]

def score (P : Measure Ω) (T δ L : ℝ) (X Y : Path Ω) (s h : ℝ) :=
  ∫ w, (∫ x, timeWeight T (s+h) x *
    convex δ L (smooth X s h x w - smooth Y s h x w) (smooth X s h x w + smooth Y s h x w)) ∂P

def zeroScore (P : Measure Ω) (T δ L : ℝ) (u₀ v : Density Ω) (s : ℝ) :=
  ∫ w, (∫ x, timeWeight T s x * convex δ L
    (u₀ s.toNNReal w x - v s.toNNReal w x) (u₀ s.toNNReal w x + v s.toNNReal w x)) ∂P

def deficit (P : Measure Ω) (τ T δ L : ℝ) (X Y : Path Ω) (u₀ v : Density Ω) (h : ℝ) :=
  ∫ s in Ioc τ T, zeroScore P T δ L u₀ v s - score P T δ L X Y s h

def flux (P : Measure Ω) (τ T a δ L : ℝ) (u₀ v : Density Ω) (h : ℝ) :=
  ∫ w, (∫ s in Ioc τ T, ∫ x, timeWeight T (s+h) x *
    compensator a δ L h x (u₀ s.toNNReal w) (v s.toNNReal w)) ∂P

end Remainders
open Remainders

def Lemma213 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State, ∀ τ > 0, ∀ T > τ,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X u₀ → Solution a P 𝓕 N μ Y v →
    ∀ δ > 0, ∀ L ≥ 1,
    let d := deficit P τ T δ L X Y u₀ v
    Tendsto d (𝓝[>] 0) (𝓝 0) ∧ (∀ h ∈ Ioc (0:ℝ) 1, 0 ≤ d h) ∧
    IntegrableOn (flux P τ T a δ L u₀ v) (Ioc 0 1) ∧
    ∀ h ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ d h ∧
      score P T δ L X Y T h - score P T δ L X Y τ h =
        -deriv d h + flux P τ T a δ L u₀ v h

end Manuscript

#print axioms Manuscript.Remainders.flux
#print axioms Manuscript.Lemma213

