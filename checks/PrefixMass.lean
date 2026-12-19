import StableHeat.Statement.Screen

noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Mix (grid)
open SPDE

/-- One-based indexing as in equation (4.18). The center x is
arbitrary so the same formula also applies at accepted marks. -/
def prefixMass (a L x : ℝ) (η : State) (k : ℕ) :=
  ∑ j ∈ Finset.Icc 1 k, (1 - exp (-(L * (grid j ^ (-p a) *
    ∫ y, exp (-(y-x)^2/(64*grid j)) ∂(η : Measure ℝ)))))

theorem prefix_eq (a L x : ℝ) (η : State) (k : ℕ) :
    Mix.ledger a L x k η = prefixMass a L x η k := by
  rw [ledger_eq]
  unfold screenSum prefixMass
  refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _,Nat.succ_le_of_lt hi⟩
  · intro i _ j _ he
    exact Nat.succ.inj he
  · intro j hj
    have hh := Finset.mem_Icc.mp hj
    exact ⟨j-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i _
    rfl

theorem prefixes_iff {a L x k C : ℝ} (hC : 0 ≤ C) (η : State) (J : ℕ) :
    (∀ n ≤ J, Mix.ledger a L x n η ≤ k*n+C) ↔
    ∀ n ∈ Finset.Icc 1 J, prefixMass a L x η n ≤ k*n+C := by
  constructor
  · intro h n hn
    rw [← prefix_eq]
    exact h n (Finset.mem_Icc.mp hn).2
  · intro h n hn
    cases n with
    | zero => simpa [ledger_eq,screenSum] using hC
    | succ n =>
      rw [prefix_eq]
      exact h _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos _,hn⟩)

end StableHeat.Statement

#print axioms StableHeat.Statement.prefix_eq
#print axioms StableHeat.Statement.prefixes_iff

