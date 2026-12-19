import checks.Specification
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Cutoff

abbrev domain (T : ℝ) := (volume.restrict (Ioc (0:ℝ) T)).prod (volume : Measure ℝ)
abbrev Space (T : ℝ) := Lp ℝ 1 (domain T)
scoped instance (T) : MeasurableSpace (Space T) := borel _
scoped instance (T) : BorelSpace (Space T) := ⟨rfl⟩

variable {Ω : Type*} [m : MeasurableSpace Ω]

def densityOn (v : Density Ω) (w : Ω) (z : ℝ × ℝ) := v z.1.toNNReal w z.2

open scoped Classical in
def asL1 (v : Density Ω) (T : ℝ) (w : Ω) : Space T :=
  if h : Integrable (densityOn v w) (domain T) then h.toL1 (densityOn v w) else 0

def Represents (P : Measure Ω) (v : Density Ω) (T : ℝ) : Prop :=
  ∀ᵐ w ∂P, ⇑(asL1 v T w) =ᵐ[domain T] densityOn v w

open scoped ContDiff in
def Equation (a d : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (μ : State) (X : Path Ω) (v : Density Ω) : Prop :=
  Adapted 𝓕 X ∧ (∀ᵐ w ∂P, IsCadlag (fun t => X t w)) ∧ (∀ᵐ w ∂P, X 0 w = μ) ∧
  (∀ t w y, 0 ≤ v t w y) ∧
  Measurable[𝓕.predictable.prod inferInstance] (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) ∧
  (∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), (X p.2.toNNReal p.1 : Measure ℝ) =
    volume.withDensity fun y => ENNReal.ofReal (v p.2.toNNReal p.1 y)) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∃ I : ℝ≥0 → Ω → ℝ,
    (∀ᵐ w ∂P, IsCadlag (fun t => I t w)) ∧
    (∀ t, Integral a P 𝓕 N t (fun w p => if p.1 ∈ Ioc 0 (t:ℝ) then
      φ p.2.1 * max (v p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 - d) 0 else 0) (I t)) ∧
    ∀ᵐ w ∂P, ∀ t, (∫ y, φ y ∂(X t w : Measure ℝ)) = (∫ y, φ y ∂(μ : Measure ℝ)) +
      1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y, deriv (deriv φ) y ∂(X s.toNNReal w : Measure ℝ)) +
      I t w

structure Construction where
  state : ℝ → State → Measure Mark → ℝ → State
  density : ℝ → State → Measure Mark → ℝ → ℝ → ℝ
  mstate : Measurable (fun p : ℝ × State × Measure Mark × ℝ =>
    state p.1 p.2.1 p.2.2.1 p.2.2.2)
  mdensity : Measurable (fun p : ℝ × State × Measure Mark × ℝ × ℝ =>
    density p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

def Construction.process (B : Construction) (N : Ω → Measure Mark) (μ : State) (d : ℝ) :
    Path Ω := fun t w => B.state d μ (N w) t

def Construction.field (B : Construction) (N : Ω → Measure Mark) (μ : State) (d : ℝ) :
    Density Ω := fun t w => B.density d μ (N w) t

end Cutoff
open Cutoff

/-- One measurable map for all initial states, cutoff sizes and noise spaces.
The limit law is that of *any* solution, on any probability space. -/
def Proposition31 : Prop :=
  Existence ∧ (∀ T, domain T = (volume.restrict (Icc (0:ℝ) T)).prod (volume : Measure ℝ)) ∧
  ∀ a ∈ Ioo (1:ℝ) 2, ∃ B : Construction,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}, IsNoise a P 𝓕 N → ∀ μ : State,
    (∀ d > 0, Equation a d P 𝓕 N μ (B.process N μ d) (B.field N μ d) ∧
      (∀ η : State, (μ : Measure ℝ) ≤ η → ∀ᵐ w ∂P, ∀ t,
        (B.process N μ d t w : Measure ℝ) ≤ B.process N η d t w) ∧
      ∀ T, Represents P (B.field N μ d) T) ∧
    ∀ {Ω' : Type u'} [m' : MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
      {𝓖 : Filtration ℝ≥0 m'} {M : Ω' → Measure Mark} {Y : Path Ω'} {v : Density Ω'},
      IsNoise a Q 𝓖 M → Solution a Q 𝓖 M μ Y v →
      ∀ T, Represents Q v T ∧ TendstoInDistribution (Ω := fun _ : ℝ => Ω) (m := fun _ => m)
        (fun d => asL1 (B.field N μ d) T) (𝓝[>] 0) (asL1 v T) (fun _ => P) Q

end Manuscript

#print axioms Manuscript.Cutoff.Equation
#print axioms Manuscript.Cutoff.asL1
#print axioms Manuscript.Cutoff.Construction.process
#print axioms Manuscript.Proposition31

