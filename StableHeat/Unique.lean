import StableHeat.End.Recover
import StableHeat.Critical
import StableHeat.SPDE.Zero

/-!
# Pathwise uniqueness up to and including the critical index
-/
noncomputable section
namespace StableHeat.SPDE
open Set MeasureTheory Physical
variable {a T : ℝ} {μ : State} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m}
  {N : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

theorem Solution.same_state (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (ht : 0 ≤ T) :
    X T =ᵐ[P] Y T := by
  rcases ht.eq_or_lt with rfl|ht
  · filter_upwards [hx.initial,hy.initial] with ω hu hv
    exact hu.trans hv.symm
  have he : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᵐ x, M (mesh n) x (X T ω) = M (mesh n) x (Y T ω) :=
    ae_all_iff.mpr fun n => vanishing_profiles hx hy ha hl ht (mesh_small n)
  exact he.mono fun _ h => state_eq h

/-- Proposition 2.7 for any finite initial measure in any probability space. -/
theorem pathwise_unique (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (μ : State) :
    UniqueAt a μ := by
  intro Ω m P hP ℱ N X Y u v hx hy
  exact of_fixed_times hx.cadlag hy.cadlag fun _ ht => hx.same_state hy ha hl ht

/-- The uniqueness assertion of Theorem 1.2, including the zero initial state. -/
theorem unique_through_critical (ha : a ∈ Ioo (1:ℝ) 2)
    (h : a ≤ critical ∨ μ = 0) : UniqueAt a μ := by
  rcases h with h|rfl
  · exact pathwise_unique ha ((critical_regimes ha).1.mpr h) μ
  · exact zero_unique _

end StableHeat.SPDE
