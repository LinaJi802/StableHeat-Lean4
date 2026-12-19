import StableHeat.Pack.Ball

/-! Pathwise control of the total weight and of every strictly less singular future interaction. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark}


lemma grid_shell (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ j, grid (j+1) < r ∧ r ≤ grid j :=
  exists_nat_pow_near_of_lt_one hr hr' (by norm_num : 0 < (1/2:ℝ)) (by norm_num)

lemma grid_power (hc : 0 < c) : Summable (fun j => grid j^c) := by
  have hh := summable_geometric_of_lt_one (rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) c)
    (rpow_lt_one (by norm_num) (by norm_num) hc)
  exact hh.congr fun j => by
    rw [grid,← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num)]

def levelCost (B G K : ℝ) (j : ℕ) := K*(2*grid j)^B*grid (j+1)^(-G)
def series (B G K : ℝ) := ∑' j, levelCost B G K j
lemma level_nn (B G) (hK : 0 ≤ K) (j) : 0 ≤ levelCost B G K j :=
  mul_nonneg (mul_nonneg hK (rpow_nonneg (mul_pos two_pos (grid_pos j)).le _))
    (rpow_nonneg (grid_pos _).le _)
lemma series_nn (B G) (hK : 0 ≤ K) : 0 ≤ series B G K :=
  tsum_nonneg (level_nn _ _ hK)
lemma level_sum (h : G < B) (K) : Summable (levelCost B G K) := by
  refine ((grid_power (sub_pos.mpr h)).mul_left (K*2^B*(1/2:ℝ)^(-G))).congr fun j => ?_
  have hg := grid_pos j
  rw [levelCost,show grid (j+1) = grid j*(1/2) by rw [Mix.grid_succ]; ring,
    mul_rpow hg.le (by norm_num),mul_rpow two_pos.le hg.le,sub_eq_add_neg,rpow_add hg]
  ring

namespace Packed
variable (h : Packed B K b S)
include h
lemma total (hb : b ∈ Icc (0:ℝ) 1) (hB : 0 ≤ B) (hK : 0 ≤ K) : S.card*b ≤ K+1 := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero,zero_mul]; positivity
  obtain ⟨q,hq,hl⟩ := S.exists_max_image Prod.fst he
  have hu : (S.erase q).card*b ≤ K*1^B := by
    refine h.earlier hb.1 hB hK hq zero_lt_one ?_
    intro p hp
    obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
    exact ⟨hp,lt_of_le_of_ne (hl _ hp) (fun e => hn (h.time _ hp _ hq e)),
      box_sep (h.box _ hp) (h.box _ hq)⟩
  rw [one_rpow,mul_one] at hu
  rw [← Finset.card_erase_add_one hq,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add hu hb.2

lemma future (hb : 0 ≤ b) (hG : 0 ≤ G) (hg : G < B) (hK : 0 ≤ K) (hp : p ∈ S) :
    ∑ q ∈ S, price G b p q ≤ ENNReal.ofReal (series B G K) := by
  let f := fun q : Mark => fun j : ℕ => if p.1 < q.1 ∧ sep p q ≤ grid j then
      ENNReal.ofReal (b*grid (j+1)^(-G)) else 0
  have he : ∑ q ∈ S, price G b p q ≤ ∑ q ∈ S, ∑' j, f q j := by
    refine Finset.sum_le_sum fun q hq => ?_
    rcases le_or_gt q.1 p.1 with ht|ht
    · rw [price_zero _ _ ht]; exact zero_le
    obtain ⟨j,h₁,h₂⟩ := grid_shell (sep_pos ht) (box_sep (h.box _ hp) (h.box _ hq))
    refine le_trans ?_ (le_tsum (f q) j)
    rw [price_eq _ _ ht]
    unfold f
    rw [ite_eq_left (And.intro ht h₂)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (grid_pos _) h₁.le (neg_nonpos.mpr hG)) hb)
  refine he.trans ?_
  rw [← Summable.tsum_finsetSum (f := f) (fun _ _ => CompleteLattice.summable),
    series,ENNReal.ofReal_tsum_of_nonneg (level_nn _ _ hK) (level_sum hg K)]
  refine tsum_le_tsum fun j => ?_
  unfold f
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (h.ball hb (hG.trans hg.le) hK hp (grid_pos j)) (rpow_nonneg (grid_pos _).le _))

end Packed
end StableHeat.Selection

