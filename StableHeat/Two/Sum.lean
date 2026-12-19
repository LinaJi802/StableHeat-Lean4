import StableHeat.Two.Pairs

/-! The charge summed over later accepted points is bounded on every roster. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u v : Cut.States} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark}


open Cut (Target States net Ordered evolve walk)
variable {D₀ : Target} {ϖ : World}

def off (a B K : ℝ) (D₀ : Target) (H : Bounds) :=
  pairRate D₀ a H * series B D₀.power K
lemma off_nn (a B) (hk : 0 ≤ K) (D₀ H) : 0 ≤ off a B K D₀ H :=
  mul_nonneg (pairRate_pos ..).le (series_nn _ _ hk)
def sumPairs (Y : World → Mark → Mark → ℝ≥0∞) (ω : World) :=
  ∫⁻ p, ∫⁻ q, Y ω p q ∂N ω ∂N ω
lemma msumPairs (hy : jointM Y) : Measurable (sumPairs Y) :=
  mN measurable_id' (F := fun ω p => ∫⁻ q, Y ω p q ∂N ω)
    (mN measurable_fst (F := fun v q => Y v.1 v.2 q) hy)

namespace Roster
variable (h : Roster a d μ B K U ω S)
include h
lemma pair_sum (hf : ∀ p q, Y ω p q ≠ 0 → U.take a d μ B K ω p ∧ U.take a d μ B K ω q) :
    sumPairs Y ω = ∑ p ∈ S, ∑ q ∈ S, Y ω p q := by
  unfold sumPairs
  rw [h.total (F := fun p => ∫⁻ q, Y ω p q ∂N ω) (fun p he => ?_)]
  · exact Finset.sum_congr rfl fun p _ => h.total (fun q hq => (hf p q hq).2)
  by_contra hn
  exact he ((lintegral_congr fun q => show Y ω p q = 0 from
    Classical.byContradiction fun hq => hn (hf _ _ hq).1).trans (lintegral_zero ..))

lemma bill_sum (hk : 0 ≤ K) (hg : D₀.power < B) :
    sumPairs (U.pairBill a d μ B K D₀) ω ≤ ENNReal.ofReal (off a B K D₀ U.H) *
      ∫⁻ p, flag (U.take a d μ B K ω p)*ENNReal.ofReal (U.finalM a d μ ω p) ∂N ω := by
  have he : ∀ p q, U.pairBill a d μ B K D₀ ω p q ≠ 0 →
      U.take a d μ B K ω p ∧ U.take a d μ B K ω q := by
    intro p q hn
    by_contra he
    exact hn (by rw [Rule.pairBill,no he,zero_mul])
  have hp : ∀ p, flag (U.take a d μ B K ω p)*ENNReal.ofReal (U.finalM a d μ ω p) ≠ 0 →
      U.take a d μ B K ω p := by
    intro p hn
    by_contra he
    exact hn (by rw [no he,zero_mul])
  rw [h.pair_sum he,h.total hp,Finset.mul_sum]
  refine Finset.sum_le_sum fun p h₁ => ?_
  have hi := h.packed.future (weight_pos ..).le D₀.power_pos.le hg hk h₁
  rw [yes (h.take h₁),one_mul,off,ENNReal.ofReal_mul (pairRate_pos ..).le]
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hi (ENNReal.ofReal
    (pairRate D₀ a U.H))) (ENNReal.ofReal (U.finalM a d μ ω p)))
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun q h₂ => by
    rw [Rule.pairBill,yes ⟨h.take h₁,h.take h₂⟩,one_mul,unitPrice]
end Roster

lemma Ready.sum_off (hr : Ready a d μ B K c D₀ U) :
    pairs a (U.duet a d μ B K D₀) ≤
      ENNReal.ofReal (off a B K D₀ U.H) * U.supply a d μ B K := by
  refine (charged_pairs hr.toSelected D₀).trans ?_
  rw [← hr.toSelected.total_terminal,counts,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hr.toSelected.lists] with ω hw
  obtain ⟨S,hS⟩ := hw
  exact hS.bill_sum hr.hK.le hr.power

end StableHeat.Selection
