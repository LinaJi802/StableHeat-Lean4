import StableHeat.Poisson.Integral
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Weak solutions and the common-noise requirement (Definition 1.1)

Time is represented by real numbers. Only nonnegative times enter the
equation. Paths are extended constantly to the left of zero when testing
the càdlàg property. All integrands use the supplied predictable density.
-/
noncomputable section
namespace StableHeat.SPDE
open MeasureTheory Set Real Filter Topology Poisson
abbrev State := FiniteMeasure ℝ
abbrev Path (Ω : Type*) := ℝ → Ω → State
abbrev Density (Ω : Type*) := ℝ → Ω → ℝ → ℝ

def eval (μ : State) (φ : ℝ → ℝ) := ∫ y, φ y ∂(μ : Measure ℝ)
def mass (μ : State) : ℝ := μ.mass
def lap (φ : ℝ → ℝ) := deriv (deriv φ)
open scoped ContDiff in
def Test (φ : ℝ → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

@[simp] lemma eval_one (μ : State) : eval μ (fun _ => 1) = mass μ := by
  simp only [eval,integral_const,smul_eq_mul,mul_one,measureReal_def,
    ← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,mass]

lemma mass_nn (μ : State) : 0 ≤ mass μ := μ.mass.2
@[simp] lemma mass_zero (μ : State) : mass μ = 0 ↔ μ = 0 := by
  rw [mass,NNReal.coe_eq_zero,FiniteMeasure.mass_zero_iff]

lemma mass_cont : Continuous mass :=
  NNReal.continuous_coe.comp FiniteMeasure.continuous_mass

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Predictable σ-field for a real-indexed filtration, given by its
generating left-continuous adapted indicator processes. -/
@[instance_reducible] def pred (ℱ : Filtration ℝ m) : MeasurableSpace (ℝ × Ω) :=
  MeasurableSpace.generateFrom {B | ∃ s A, MeasurableSet[ℱ s] A ∧ B = Ioi s ×ˢ A}

def Predictable (ℱ : Filtration ℝ m) (u : Density Ω) : Prop :=
  @Measurable ((ℝ × Ω) × ℝ) ℝ ((pred ℱ).prod inferInstance) inferInstance
    (fun w => u w.1.1 w.1.2 w.2)

def drift (X : Path Ω) (φ : ℝ → ℝ) (ω : Ω) (s t : ℝ) :=
  (1/2:ℝ) * ∫ r in Ioc s t, eval (X r ω) (lap φ)

def innovation (X : Path Ω) (φ : ℝ → ℝ) (σ : Ω → ℝ) (s t : ℝ) (ω : Ω) :=
  eval (X (min t (σ ω)) ω) φ - eval (X (min s (σ ω)) ω) φ -
    drift X φ ω (min s (σ ω)) (min t (σ ω))

def integrand (a : ℝ) (u : Density Ω) (φ : ℝ → ℝ) (σ : Ω → ℝ)
    (s t : ℝ) (ω : Ω) (p : Mark) :=
  if p.1 ∈ Ioc (min s (σ ω)) (min t (σ ω)) then
    φ p.2.1 * u p.1 ω p.2.1 ^ (1/a) * p.2.2 else 0

/-- A common localization for the stochastic integrals. A natural choice is
time n cut off when the integral of the total mass reaches n. -/
structure Localization (P : Measure Ω) (ℱ : Filtration ℝ m) (X : Path Ω) (τ : ℕ → Ω → ℝ) : Prop where
  stopping : ∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop ℝ))
  bounds : ∀ (n : ℕ) ω, τ n ω ∈ Icc (0:ℝ) n
  increasing : ∀ ω, Monotone (fun n => τ n ω)
  exhaust : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop atTop
  control : ∀ (n : ℕ), ∀ᵐ ω ∂P, (∫ r in Ioc 0 (τ n ω), mass (X r ω)) ≤ n

/-- The integral is defined by the local L¹ closure of predictable
elementary compensated Poisson integrals. The càdlàg left hand side
specifies the process version. -/
structure Solution {a : ℝ} {P : Measure Ω} {ℱ : Filtration ℝ m}
    (N : Noise a P ℱ) (μ : State) (X : Path Ω) (u : Density Ω) : Prop where
  adapted : ∀ t ≥ 0, Measurable[ℱ t] (X t)
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X (max t 0) ω)
  initial : ∀ᵐ ω ∂P, X 0 ω = μ
  nonneg : ∀ t ω y, 0 ≤ u t ω y
  predictable : Predictable ℱ u
  represents : ∀ᵐ w ∂P.prod (volume.restrict (Ioi (0:ℝ))),
    (X w.2 w.1 : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (u w.2 w.1 y)
  equation : ∃ τ, Localization P ℱ X τ ∧
    ∀ n (φ : ℝ → ℝ), Test φ → ∀ s ≥ 0, ∀ t ≥ s,
      IsIntegral N (∀ y, 0 ≤ φ y) s t (integrand a u φ (τ n) s t)
        (innovation X φ (τ n) s t)

def Indistinguishable (P : Measure Ω) (X Y : Path Ω) :=
  ∀ᵐ ω ∂P, ∀ t ≥ 0, X t ω = Y t ω

universe u

def UniqueAt (a : ℝ) (μ : State) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} (N : Noise a P ℱ) {X Y : Path Ω} {u v : Density Ω},
    Solution N μ X u → Solution N μ Y v → Indistinguishable P X Y

def SeparatedAt (a : ℝ) (μ : State) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (N : Noise a P ℱ)
    (X Y : Path Ω) (u v : Density Ω), Solution N μ X u ∧ Solution N μ Y v ∧
    0 < ∫ s in Icc (1:ℝ) 3, P.real {ω | X s ω ≠ Y s ω}

end StableHeat.SPDE
