import checks.MultiByStopping
import checks.CutoffDriftIdentity
import StableHeat.Transfer.Atom

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}


variable {J n : ℕ}
local notation "p₀" => StableHeat.p
lemma grid_inverse_sum (hp : 1 < p₀ a) (i) :
    ∑ j ∈ Finset.range i, grid (j+1)^(-p₀ a) ≤ 2*grid i^(-p₀ a) := by
  induction i with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    have := grid_pos 0
    positivity
  | succ i ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih,grid_double hp i]

lemma atom_series (hp : 1 < p₀ a) (hi : i ≤ J) :
    (∑ j ∈ Finset.range i, (grid J/grid (j+1))^p₀ a) ≤ 2 := by
  have hj := grid_pos J
  simp_rw [div_rpow hj.le (grid_pos _).le,div_eq_mul_inv,← rpow_neg (grid_pos _).le]
  rw [← Finset.mul_sum]
  have hy : grid i^(-p₀ a) ≤ grid J^(-p₀ a) :=
    rpow_le_rpow_of_nonpos hj (grid_anti hi) (by linarith)
  refine (mul_le_mul_of_nonneg_left ((grid_inverse_sum hp i).trans
    (mul_le_mul_of_nonneg_left hy (by norm_num))) (by positivity)).trans_eq ?_
  rw [rpow_neg hj.le]
  have := rpow_pos_of_pos hj (p₀ a)
  field_simp

theorem atom_charge (hp : 1 < p₀ a) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hw : y ∈ Icc 0 (B*grid J^p₀ a)) (hi : i ≤ J) (ν x) :
    Mix.ledger a L x i (place ν x y) - Mix.ledger a L x i ν ≤
      B * L * (∑ j ∈ Finset.range i, (grid J/grid (j+1))^p₀ a) ∧
    B * L * (∑ j ∈ Finset.range i, (grid J/grid (j+1))^p₀ a) ≤ (2*B)*L := by
  refine ⟨?_,(mul_le_mul_of_nonneg_left (atom_series hp hi) (mul_nonneg hB hL)).trans_eq
    (by ring)⟩
  rw [Mix.ledger,Mix.ledger,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hh := grid_pos (j+1)
  have ht := bill_place a ν x j hL hw.1
  apply (sub_le_iff_le_add'.mpr ht).trans
  rw [div_rpow (grid_pos _).le hh.le,rpow_neg hh.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.2 hL)
    (by positivity : 0 ≤ (grid (j+1)^p₀ a)⁻¹)).trans_eq ?_
  ring

end StableHeat.Cut

#print axioms StableHeat.Cut.grid_inverse_sum
#print axioms StableHeat.Cut.atom_series
#print axioms StableHeat.Cut.atom_charge

