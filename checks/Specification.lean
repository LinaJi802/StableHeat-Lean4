import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Cadlag

/-!
# A standalone specification of Definition 1.1 and Theorem 1.2

This file imports only mathlib. No theorem or definition from the proof
library occurs here. The implementation is connected in Contract.lean.
A mark has coordinates (time, position, size). We extend the intensity
to all of ℝ³ by zero at nonpositive times or sizes.
-/

noncomputable section
namespace Manuscript
open Real MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal NNReal
universe u

abbrev Mark := ℝ × ℝ × ℝ
abbrev State := FiniteMeasure ℝ
abbrev Path (Ω : Type*) := ℝ≥0 → Ω → State
abbrev Density (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ

def intensity (a : ℝ) : Measure Mark :=
  (volume.restrict (Ioi (0:ℝ))).prod (volume.prod
    ((volume.restrict (Ioi (0:ℝ))).withDensity
      fun z => ENNReal.ofReal (a*(a-1)/Gamma (2-a) * z^(-1-a))))

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Counts of an adapted Poisson random measure on a usual filtration,
with the restriction to every future time interval independent of the past. -/
structure IsNoise (a : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
    (N : Ω → Measure Mark) : Prop where
  right : 𝓕.IsRightContinuous
  complete : 𝓕.IsComplete P
  measurable : Measurable N
  positive : ∀ᵐ w ∂P, ∀ᵐ p ∂N w, 0 < p.1 ∧ 0 < p.2.2
  adapted : ∀ t : ℝ≥0, ∀ B : Set Mark, MeasurableSet B →
    (∀ p ∈ B, p.1 ∈ Ioc 0 (t:ℝ)) → Measurable[𝓕 t] fun w => N w B
  counts : ∀ B : Set Mark, MeasurableSet B → intensity a B < ∞ →
    P.map (fun w => N w B) =
      (poissonMeasure (intensity a B).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)
  independent : ∀ {ι : Type} [Fintype ι] (B : ι → Set Mark), (∀ i, MeasurableSet (B i)) →
    (∀ i, intensity a (B i) < ∞) → Pairwise (Disjoint on B) →
      iIndepFun (fun i w => N w (B i)) P
  future : ∀ s : ℝ≥0, Indep (𝓕 s)
    (MeasurableSpace.comap (fun w => (N w).restrict {p | (s:ℝ) < p.1}) inferInstance) P

/-- Elementary predictable integrands on (r,T]. A branch uses only
information available at its left endpoint. Each new summand is a bounded
deterministic measurable function on a set of finite intensity. -/
inductive Elementary (a : ℝ) (𝓕 : Filtration ℝ≥0 m) (T : ℝ≥0) :
    ℝ≥0 → (Ω → Mark → ℝ) → Prop
  | zero (r) : Elementary a 𝓕 T r (fun _ _ => 0)
  | choose {r F G} (B : Set Ω) [DecidablePred (· ∈ B)] (hB : MeasurableSet[𝓕 r] B)
      (hF : Elementary a 𝓕 T r F) (hG : Elementary a 𝓕 T r G) :
      Elementary a 𝓕 T r (B.piecewise F G)
  | extend {r s F} (hr : r ≤ s) (hs : s ≤ T) {f : Mark → ℝ} (hf : Measurable f)
      (hb : ∃ C : ℝ, ∀ p, |f p| ≤ C) (ht : ∀ p, p.1 ∉ Ioc (r:ℝ) (s:ℝ) → f p = 0)
      (hn : intensity a (support f) < ∞) (hF : Elementary a 𝓕 T s F) :
      Elementary a 𝓕 T r (fun w p => f p + F w p)

def cost (x : ℝ) := min (x^2) |x|

/-- The local compensated integral defined by convergence in probability.
The second limit consists entirely of ordinary integrals. -/
def Integral (a : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (T : ℝ≥0) (H : Ω → Mark → ℝ) (Z : Ω → ℝ) : Prop :=
  Measurable (uncurry H) ∧ (∀ᵐ w ∂P, Integrable (fun p => cost (H w p)) (intensity a)) ∧
  ∃ D : ℕ → Ω → Mark → ℝ, (∀ n, Elementary a 𝓕 T 0 (D n)) ∧
    TendstoInMeasure P (fun n w => ∫ p, cost (D n w p - H w p) ∂intensity a)
      atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun n w =>
      (∫ p, D n w p ∂N w) - ∫ p, D n w p ∂intensity a) atTop Z

open scoped ContDiff in
/-- Definition 1.1. There is no extra initial-value hypothesis.
The single null set in the equation may depend on the smooth test. -/
def Solution (a : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (μ : State) (X : Path Ω) (v : Density Ω) : Prop :=
  Adapted 𝓕 X ∧ (∀ᵐ w ∂P, IsCadlag (fun t => X t w)) ∧
  (∀ t w y, 0 ≤ v t w y) ∧
  Measurable[𝓕.predictable.prod inferInstance] (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) ∧
  (∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), (X p.2.toNNReal p.1 : Measure ℝ) =
    volume.withDensity fun y => ENNReal.ofReal (v p.2.toNNReal p.1 y)) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∃ I : ℝ≥0 → Ω → ℝ,
    (∀ t, Integral a P 𝓕 N t (fun w p => if p.1 ∈ Ioc 0 (t:ℝ) then
      φ p.2.1 * v p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 else 0) (I t)) ∧
    ∀ᵐ w ∂P, ∀ t, (∫ y, φ y ∂(X t w : Measure ℝ)) = (∫ y, φ y ∂(μ : Measure ℝ)) +
      1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y, deriv (deriv φ) y ∂(X s.toNNReal w : Measure ℝ)) +
      I t w

def heat (t x : ℝ) := (√(2*π*t))⁻¹ * exp (-(x^2)/(2*t))

def Profile (a : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ V : ℝ → ℝ → ℝ → ℝ, (∀ L > 0,
    Measurable (uncurry (V L)) ∧ (∀ t > 0, ∀ x, 0 ≤ V L t x) ∧
    ∀ t > 0, ∀ x, V L t x = L * heat t x -
      ∫ s in Ioo 0 t, ∫ y, heat (t-s) (x-y) * V L s y ^ a) ∧
    ∀ x, Tendsto (fun L => V L 1 x) atTop (𝓝 (F x))

open scoped ContDiff in
def energies (a : ℝ) : Set ℝ :=
  {r | ∃ F g v : ℝ → ℝ, Profile a F ∧
    MemLp g 2 (gaussianReal 0 1) ∧ MemLp v 2 (gaussianReal 0 1) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv φ x * g x) = -(∫ x, φ x * v x)) ∧
    (∫ x, g x ^ 2 ∂gaussianReal 0 1) = 1 ∧
    (∫ x, 1/2 * |v x| ^ 2 + a * F x ^ (a-1) * g x ^ 2 ∂gaussianReal 0 1) = r}

def Λ (a : ℝ) := sInf (energies a)

def Unique (a : ℝ) (μ : State) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark), IsNoise a P 𝓕 N →
    ∀ (X Y : Path Ω) (v w : Density Ω), Solution a P 𝓕 N μ X v → Solution a P 𝓕 N μ Y w →
      ∀ᵐ z ∂P, ∀ t, X t z = Y t z

def Separated (a : ℝ) (μ : State) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
    (X Y : Path Ω) (v w : Density Ω),
    IsNoise a P 𝓕 N ∧ Solution a P 𝓕 N μ X v ∧ Solution a P 𝓕 N μ Y w ∧
    0 < ∫ s in Icc (1:ℝ) 3, P.real {z | X s.toNNReal z ≠ Y s.toNNReal z}

def ZeroSolution (a : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark), IsNoise a P 𝓕 N →
    Solution a P 𝓕 N 0 (fun _ _ => 0) (fun _ _ _ => 0) ∧
    ∀ (X : Path Ω) (v : Density Ω), Solution a P 𝓕 N 0 X v → ∀ᵐ z ∂P, ∀ t, X t z = 0

def Theorem12 : Prop :=
  ContinuousOn Λ (Ioo (1:ℝ) 2) ∧ StrictAntiOn Λ (Ioo (1:ℝ) 2) ∧
  ∃ c ∈ Ioo (1:ℝ) 2, Λ c = 1 ∧ (∀ a ∈ Ioo (1:ℝ) 2, Λ a = 1 → a = c) ∧
    1.91668358684080516 < c ∧ c < 1.91668358684080517 ∧
    (∀ a : ℝ, 1 < a → a ≤ c → ∀ μ : State, Unique.{u} a μ) ∧
    (∀ a : ℝ, c < a → a < 2 → ∀ μ : State,
      0 < (∫ _ : ℝ, (1:ℝ) ∂(μ : Measure ℝ)) → Separated a μ) ∧
    ∀ a ∈ Ioo (1:ℝ) 2, ZeroSolution.{u} a

def Existence : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ μ : State,
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
    (X : Path Ω) (v : Density Ω), IsNoise a P 𝓕 N ∧ Solution a P 𝓕 N μ X v

end Manuscript

