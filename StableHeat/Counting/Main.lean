import StableHeat.Counting.Equivalence
import StableHeat.Paper.Main

/-!
# Theorem 1.2 with the count-based Poisson law

The count formulation uses mathlib's Poisson probability measure, mutual
independence of disjoint counts, and independence of the entire future
random measure from the current filtration. The integral is the limit
in probability in `StableHeat.Poisson.ProbIntegral`.
-/
noncomputable section
namespace StableHeat.Counting
open Set MeasureTheory SPDE
universe u

abbrev Solves {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {a : ℝ} (R : Rain a P ℱ) (μ : State) (X : Path Ω) (v : Density Ω) :=
  Paper.WeakSolution R.toNoise μ X v

def PathwiseUnique (a : ℝ) (μ : State) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} (N : Rain a P ℱ) {X Y : Path Ω} {v w : Density Ω},
    Solves N μ X v → Solves N μ Y w → ∀ᵐ ω ∂P, ∀ t ≥ 0, X t ω = Y t ω

def Separated (a : ℝ) (μ : State) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (N : Rain a P ℱ)
    (X Y : Path Ω) (v w : Density Ω), Solves N μ X v ∧ Solves N μ Y w ∧
    0 < ∫ s in Icc (1:ℝ) 3, P.real {ω | X s ω ≠ Y s ω}

def ZeroUnique (a : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} (N : Rain a P ℱ),
    Solves N 0 (fun _ _ => 0) (fun _ _ _ => 0) ∧
    ∀ {X : Path Ω} {v : Density Ω}, Solves N 0 X v → ∀ᵐ ω ∂P, ∀ t ≥ 0, X t ω = 0

lemma pathwise_iff (a μ) : PathwiseUnique.{u} a μ ↔ Paper.PathwiseUnique.{u} a μ := by
  constructor
  · intro h Ω m P hP ℱ N
    exact h (toRain N)
  · intro h Ω m P hP ℱ N
    exact h N.toNoise

lemma separated_iff (a μ) : Separated.{u} a μ ↔ Paper.Separated.{u} a μ := by
  constructor
  · rintro ⟨Ω,m,P,hP,ℱ,N,X,Y,v,w,h⟩
    exact ⟨Ω,m,P,hP,ℱ,N.toNoise,X,Y,v,w,h⟩
  · rintro ⟨Ω,m,P,hP,ℱ,N,X,Y,v,w,h⟩
    exact ⟨Ω,m,P,hP,ℱ,toRain N,X,Y,v,w,h⟩

theorem existence {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    ∃ X v, Solves (toRain (Joint.rain a)) μ X v := Paper.existence ha μ

theorem main :
    ContinuousOn Lambda (Ioo (1:ℝ) 2) ∧ StrictAntiOn Lambda (Ioo (1:ℝ) 2) ∧
    (∃! a ∈ Ioo (1:ℝ) 2, Lambda a = 1) ∧
    critical ∈ Ioo (1:ℝ) 2 ∧ Lambda critical = 1 ∧
    1.91668358684080516 < critical ∧ critical < 1.91668358684080517 ∧
    (∀ a : ℝ, 1 < a → a ≤ critical → ∀ μ : State, PathwiseUnique.{u} a μ) ∧
    (∀ a : ℝ, critical < a → a < 2 → ∀ μ : State, 0 < mass μ → Separated.{0} a μ) ∧
    (∀ a ∈ Ioo (1:ℝ) 2, ZeroUnique.{u} a) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := Paper.main.{u}
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_,?_,?_⟩
  · exact fun a h l μ => (pathwise_iff a μ).mpr (h₈ a h l μ)
  · exact fun a h l μ p => (separated_iff a μ).mpr (h₉ a h l μ p)
  · intro a ha Ω m P hP ℱ N
    exact h₁₀ a ha N.toNoise

theorem classification {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    (PathwiseUnique.{0} a μ ↔ a ≤ critical ∨ μ = 0) ∧
    (Separated.{0} a μ ↔ critical < a ∧ 0 < mass μ) := by
  rw [pathwise_iff,separated_iff]
  exact Paper.classification ha μ

end StableHeat.Counting
