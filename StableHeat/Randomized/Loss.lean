import StableHeat.Randomized.Decide

/-! Charging every rejection to earlier proposals and averaging the pair sum over the independent uniforms. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}


namespace Candidates
variable (h : Candidates a U.j ω S)
include h

lemma rejected_cost (d μ B K u q) :
    ENNReal.ofReal K * flag (rejected U a d μ B K ω u q) ≤
      ∑ p ∈ S, actual U a d μ B ω u p q := by
  by_cases hr : rejected U a d μ B K ω u q
  · rw [yes hr,mul_one]
    have he : ¬ spent U a d μ B K ω u q ≤ ENNReal.ofReal K :=
      fun hq => hr.2 ((h.greedy ..).mpr ⟨hr.1,hq⟩)
    rw [h.spent_eq] at he
    refine (lt_of_not_ge he).le.trans ?_
    refine le_trans ?_ (Finset.sum_le_sum_of_subset
      (show selected U a d μ B K ω u S ⊆ S from fun _ hp => (mem_selected.mp hp).1))
    refine Finset.sum_le_sum fun p hp => le_of_eq ?_
    rw [actual,yes hr.1,yes (accepted_offer (mem_selected.mp hp).2),one_mul,one_mul]
  rw [no hr,mul_zero]
  exact zero_le

lemma rejected_bound (d μ B K u) :
    ENNReal.ofReal K * (∫⁻ q, flag (rejected U a d μ B K ω u q) ∂N ω) ≤
      ∑ p ∈ S, ∑ q ∈ S, actual U a d μ B ω u p q := by
  rw [h.total,Finset.mul_sum,Finset.sum_comm (s := S) (t := S)]
  · exact Finset.sum_le_sum fun _ _ => h.rejected_cost .. 
  intro p hp
  exact of_not_not fun hn => hp (no (fun hq => hn hq.1.1))

lemma pair_sum (d μ B) :
    (∫⁻ p, ∫⁻ q, trade U a d μ B ω p q ∂N ω ∂N ω) =
    ∑ p ∈ S, ∑ q ∈ S, trade U a d μ B ω p q := by
  rw [h.total]
  · refine Finset.sum_congr rfl fun p _ => h.total ?_
    intro q hq
    exact of_not_not fun hn => hq (by simp [trade,chance_zero _ _ _ _ hn])
  intro p hp
  exact of_not_not fun hn => hp (by simp [trade,chance_zero _ _ _ _ hn])

lemma avg_loss (hl : Lambda a < 1) (d μ B K) :
    ENNReal.ofReal K * (∫⁻ u, ∫⁻ q, flag (rejected U a d μ B K ω u q) ∂N ω ∂coins) ≤
      ∫⁻ p, ∫⁻ q, trade U a d μ B ω p q ∂N ω ∂N ω := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h.pair_sum]
  refine (lintegral_mono (h.rejected_bound d μ B K)).trans_eq ?_
  have hm (p q : Mark) : Measurable (fun u => actual U a d μ B ω u p q) :=
    mactual _ _ _ _ _ measurable_const measurable_id' measurable_const measurable_const
  rw [lintegral_finsetSum _ (f := fun p u => ∑ q ∈ S, actual U a d μ B ω u p q)
    (fun p _ => Finset.measurable_fun_sum _ fun q _ => hm p q)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [lintegral_finsetSum _ (f := fun q u => actual U a d μ B ω u p q) (fun q _ => hm p q)]
  exact Finset.sum_congr rfl fun q hq => actual_mean hl h hp hq d μ B

lemma avg_offer (hl : Lambda a < 1) (d μ) :
    (∫⁻ u, ∫⁻ p, flag (offer U a d μ ω u p) ∂N ω ∂coins) =
      ∫⁻ p, ENNReal.ofReal (chance U a d μ ω p) ∂N ω := by
  have ht (u : Coins) : (∫⁻ p, flag (offer U a d μ ω u p) ∂N ω) =
      ∑ p ∈ S, flag (offer U a d μ ω u p) :=
    h.total fun p hp => of_not_not fun hn => hp (no (fun hq => hn hq.1))
  simp_rw [ht]
  rw [lintegral_finsetSum _ (f := fun p u => flag (offer U a d μ ω u p))
    (fun _ _ => mflag (moffer _ _ _ _ measurable_const measurable_id' measurable_const)),h.total]
  · exact Finset.sum_congr rfl fun p _ => offer_prob hl U d μ ω p
  exact fun _ hp => of_not_not fun hn => hp (by simp [chance_zero _ _ _ _ hn])

end Candidates

end Randomized
end StableHeat.Selection

