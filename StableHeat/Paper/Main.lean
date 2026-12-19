import StableHeat.Paper.Length

/-!
# Theorem 1.2 in the process formulation of Definition 1.1

The lower and upper endpoints here denote exact rational values. The
comparison is strict at both ends. The counterexample and the inclusion
of the critical index in the uniqueness regime are unconditional.
-/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory SPDE Poisson Joint
universe u

def PathwiseUnique (a : ℝ) (μ : State) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} (N : Noise a P ℱ) {X Y : Path Ω} {u v : Density Ω},
    WeakSolution N μ X u → WeakSolution N μ Y v → ∀ᵐ w ∂P, ∀ t ≥ 0, X t w = Y t w

def Separated (a : ℝ) (μ : State) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (N : Noise a P ℱ)
    (X Y : Path Ω) (u v : Density Ω), WeakSolution N μ X u ∧ WeakSolution N μ Y v ∧
    0 < ∫ s in Icc (1:ℝ) 3, P.real {w | X s w ≠ Y s w}

def ZeroUnique (a : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} (N : Noise a P ℱ),
    WeakSolution N 0 (fun _ _ => 0) (fun _ _ _ => 0) ∧
    ∀ {X : Path Ω} {v : Density Ω}, WeakSolution N 0 X v → ∀ᵐ w ∂P, ∀ t ≥ 0, X t w = 0

theorem pathwiseUnique_iff {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    PathwiseUnique.{u} a μ ↔ UniqueAt.{u} a μ := by
  constructor
  · intro h Ω m P hp ℱ N X Y u v hx hy
    exact h N ((weakSolution_iff ha).mpr hx) ((weakSolution_iff ha).mpr hy)
  · intro h Ω m P hp ℱ N X Y u v hx hy
    exact h N (hx.solution ha) (hy.solution ha)

theorem separated_iff {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    Separated.{u} a μ ↔ SeparatedAt.{u} a μ := by
  constructor
  · rintro ⟨Ω,m,P,hP,ℱ,N,X,Y,u,v,hx,hy,ht⟩
    exact ⟨Ω,m,P,hP,ℱ,N,X,Y,u,v,hx.solution ha,hy.solution ha,ht⟩
  · rintro ⟨Ω,m,P,hP,ℱ,N,X,Y,u,v,hx,hy,ht⟩
    exact ⟨Ω,m,P,hP,ℱ,N,X,Y,u,v,(weakSolution_iff ha).mpr hx,(weakSolution_iff ha).mpr hy,ht⟩

theorem existence {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    ∃ X u, WeakSolution (rain a) μ X u :=
  ⟨_,_,(weakSolution_iff ha).mpr (canonicalRun ha μ).solution⟩

theorem main :
    ContinuousOn Lambda (Ioo (1:ℝ) 2) ∧ StrictAntiOn Lambda (Ioo (1:ℝ) 2) ∧
    (∃! a ∈ Ioo (1:ℝ) 2, Lambda a = 1) ∧
    critical ∈ Ioo (1:ℝ) 2 ∧ Lambda critical = 1 ∧
    1.91668358684080516 < critical ∧ critical < 1.91668358684080517 ∧
    (∀ a : ℝ, 1 < a → a ≤ critical → ∀ μ : State, PathwiseUnique.{u} a μ) ∧
    (∀ a : ℝ, critical < a → a < 2 → ∀ μ : State, 0 < mass μ → Separated.{0} a μ) ∧
    (∀ a ∈ Ioo (1:ℝ) 2, ZeroUnique.{u} a) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := StableHeat.main.{u}
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_,?_,?_⟩
  · exact fun _ ha ht μ => (pathwiseUnique_iff ⟨ha,ht.trans_lt h₄.2⟩ _).mpr (h₈ _ ha ht μ)
  · exact fun _ ht ha μ hm =>
      (separated_iff ⟨h₄.1.trans ht,ha⟩ _).mpr (h₉ _ ht ha μ hm)
  · intro a ha Ω m P hp ℱ N
    exact ⟨(weakSolution_iff ha).mpr (h₁₀ _ ha N).1,fun h => (h₁₀ _ ha N).2 (h.solution ha)⟩

theorem classification {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    (PathwiseUnique.{0} a μ ↔ a ≤ critical ∨ μ = 0) ∧
    (Separated.{0} a μ ↔ critical < a ∧ 0 < mass μ) := by
  rw [pathwiseUnique_iff ha,separated_iff ha]
  exact StableHeat.classification ha μ

end StableHeat.Paper

