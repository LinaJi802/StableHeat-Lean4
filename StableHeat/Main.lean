import StableHeat.Unique
import StableHeat.Separation
import StableHeat.Existence

/-!
# A sharp threshold for pathwise uniqueness in the stochastic heat equation with stable branching

Theorem 1.2. The solution concept and both quantifications over the noise are defined
in `StableHeat.Solution`. The variational quantity `Lambda` is defined from the
point-source limit. The endpoints below are exact rational decimals.
-/
noncomputable section
namespace StableHeat
open Set MeasureTheory SPDE
universe u

/-- The zero path exists on each given noise space. Every solution with zero
initial measure agrees with that path simultaneously at all nonnegative times. -/
def ZeroSolution (a : ℝ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} (N : Poisson.Noise a P ℱ),
    Solution N 0 (fun _ _ => 0) (fun _ _ _ => 0) ∧
    ∀ {X : Path Ω} {v : Density Ω}, Solution N 0 X v → ∀ᵐ ω ∂P, ∀ t ≥ 0, X t ω = 0

/-- Theorem 1.2, including both strict endpoint comparisons, the critical case,
and the zero-initial-measure clause. -/
theorem main :
    ContinuousOn Lambda (Ioo (1:ℝ) 2) ∧ StrictAntiOn Lambda (Ioo (1:ℝ) 2) ∧
    (∃! a ∈ Ioo (1:ℝ) 2, Lambda a = 1) ∧
    critical ∈ Ioo (1:ℝ) 2 ∧ Lambda critical = 1 ∧
    1.91668358684080516 < critical ∧ critical < 1.91668358684080517 ∧
    (∀ a : ℝ, 1 < a → a ≤ critical → ∀ μ : State, UniqueAt.{u} a μ) ∧
    (∀ a : ℝ, critical < a → a < 2 → ∀ μ : State, 0 < mass μ → SeparatedAt.{0} a μ) ∧
    (∀ a ∈ Ioo (1:ℝ) 2, ZeroSolution.{u} a) := by
  obtain ⟨hc,hd,hu,he,hl,hr⟩ := threshold
  refine ⟨hc,hd,hu,critical_spec.domain,he,hl,hr,?_,?_,?_⟩
  · exact fun a ha ha' μ => unique_through_critical ⟨ha,ha'.trans_lt critical_spec.domain.2⟩
      (Or.inl ha')
  · intro a ha ha' μ hm
    have h : a ∈ Ioo (1:ℝ) 2 := ⟨critical_spec.domain.1.trans ha,ha'⟩
    exact Joint.separation h ((critical_regimes h).2.mpr ha)
      (fun e => hm.ne' ((mass_zero _).mpr e))
  · intro a ha Ω m P hP ℱ N
    exact ⟨zero_solves N ha.1,fun h => h.zero_path⟩

/-- An equivalent classification at a fixed index and initial measure. -/
theorem classification {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    (UniqueAt.{0} a μ ↔ a ≤ critical ∨ μ = 0) ∧
    (SeparatedAt.{0} a μ ↔ critical < a ∧ 0 < mass μ) := by
  constructor
  · refine ⟨?_,unique_through_critical ha⟩
    intro h
    by_contra! hn
    exact (Joint.separation ha ((critical_regimes ha).2.mpr hn.1) hn.2).not_unique h
  · constructor
    · intro h
      have hn : ¬(a ≤ critical ∨ μ = 0) := fun e => h.not_unique (unique_through_critical ha e)
      push Not at hn
      exact ⟨hn.1,lt_of_le_of_ne (mass_nn _) (Ne.symm (mt (mass_zero _).mp hn.2))⟩
    rintro ⟨ht,hm⟩
    exact Joint.separation ha ((critical_regimes ha).2.mpr ht)
      (fun e => hm.ne' ((mass_zero _).mpr e))

end StableHeat
