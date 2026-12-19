import StableHeat.Randomized.Loss

/-! Unconditional first moment. At least half of the proposed weight survives greedy acceptance. -/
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


def number (a : ℝ) (F : World → Coins → Mark → Prop) :=
  ∫⁻ v, ∫⁻ p, flag (F v.1 v.2 p) ∂N v.1 ∂sample a

lemma number_eq (a) {F : World → Coins → Mark → Prop}
    (hm : MeasurableSet {z : (World × Coins) × Mark | F z.1.1 z.1.2 z.2}) :
    number a F = ∫⁻ ω, ∫⁻ u, ∫⁻ p, flag (F ω u p) ∂N ω ∂coins ∂base a :=
  lintegral_prod _ (mN measurable_fst
    (F := fun v : World × Coins => fun p => flag (F v.1 v.2 p)) (mflag hm)).aemeasurable

lemma number_proposed (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (U : Rule) (d μ) :
    number a (offer U a d μ) = proposed U a d μ := by
  rw [number_eq _ (moffer _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd)]
  refine lintegral_congr_ae ?_
  filter_upwards [candidates ha U.j] with ω hw
  obtain ⟨S,h⟩ := hw
  exact h.avg_offer hl d μ

lemma split_offers (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (U : Rule) (d μ B K) :
    proposed U a d μ = number a (accepted U a d μ B K) + number a (rejected U a d μ B K) := by
  have hm := mflag (maccepted U a d μ B K measurable_fst.fst measurable_fst.snd measurable_snd)
  rw [← number_proposed ha hl,number,number,number,
    ← lintegral_add_left (mN measurable_fst hm)]
  refine lintegral_congr fun v => ?_
  rw [← lintegral_add_left (mflag (maccepted _ _ _ _ _ _ measurable_const measurable_const measurable_id'))]
  exact lintegral_congr fun _ => split ..

lemma loss_bound (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (μ K) (hf : Affordable a d B C (widened U)) :
    ENNReal.ofReal (floorValue (relax U.H)*K) * number a (rejected U a d μ B K) ≤
      ENNReal.ofReal (2*C*rate a) * proposed U a d μ := by
  rw [ENNReal.ofReal_mul (floorValue_pos ..).le,mul_assoc]
  refine le_trans (mul_le_mul_right ?_ _) (trade_total ha hd U μ hf)
  rw [number_eq _ (mrejected _ _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,pairs]
  refine lintegral_mono_ae ?_
  filter_upwards [candidates ha U.j] with ω hw
  obtain ⟨S,h⟩ := hw
  exact h.avg_loss hl d μ B K

lemma many (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hC : 0 < C) (μ) (hf : Affordable a d B C (widened U))
    (hK : K = thresholdCost a (2*C) (relax U.H)) :
    proposed U a d μ ≤ ENNReal.ofReal 2 * number a (accepted U a d μ B K) := by
  have hp := mul_pos (mul_pos two_pos hC) (rate_pos ha)
  have hv := floorValue_pos (relax U.H)
  have he : floorValue (relax U.H)*K = (2*C*rate a)*2 := by
    rw [hK,thresholdCost,mul_div_cancel₀ _ hv.ne']
  have h := loss_bound ha hl hd μ K hf
  rw [he,ENNReal.ofReal_mul hp.le,mul_assoc,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,double_real,
    split_offers ha hl U d μ B K,add_comm (number a (accepted U a d μ B K))] at h
  have ht := propose_finite ha U d μ
  rw [split_offers ha hl U d μ B K] at ht
  rw [split_offers ha hl U d μ B K,double_real]
  exact add_le_add le_rfl (ENNReal.le_of_add_le_add_left (ENNReal.add_ne_top.mp ht).2 h)

lemma accepted_weight (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hC : 0 < C) (hf : Affordable a d B C (widened U))
    (hK : K = thresholdCost a (2*C) (relax U.H))
    (h : ENNReal.ofReal (c * rarity a U.j) ≤ U.total a d μ) :
    ENNReal.ofReal (c*rate a) ≤ ENNReal.ofReal (weight a U.j) * number a (accepted U a d μ B K) := by
  have hu := (propose_lower ha h).trans (mul_le_mul_right (many ha hl hd hC μ hf hK) _)
  rw [mul_left_comm] at hu
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr two_pos).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul two_pos.le,← mul_assoc]
  exact hu

end Randomized
end StableHeat.Selection

