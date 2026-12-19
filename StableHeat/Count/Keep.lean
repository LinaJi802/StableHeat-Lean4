import StableHeat.Count.Reject

/-! At a fixed finite threshold at least half the expected weight survives. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}


def thresholdCost (a C : ℝ) (H : Bounds) := (C*rate a)*2 / floorValue H
lemma thresholdCost_pos (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (H) :
    0 < thresholdCost a C H :=
  div_pos (mul_pos (mul_pos hc (rate_pos ha)) two_pos) (floorValue_pos _)
lemma double_real (r : ℝ≥0∞) : ENNReal.ofReal 2*r = r+r := by
  rw [show (2:ℝ) = 1+1 by norm_num,ENNReal.ofReal_add zero_le_one zero_le_one,
    ENNReal.ofReal_one,add_mul,one_mul]

namespace Rule
variable (U : Rule)
lemma many (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hC : 0 < C) (μ) (hf : Affordable a d B C U) (hK : K = thresholdCost a C U.H) :
    U.offered a d μ ≤ ENNReal.ofReal 2 * U.taken a d μ B K := by
  have hp := mul_pos hC (rate_pos ha)
  have hv := floorValue_pos U.H
  have he : floorValue U.H*K = (C*rate a)*2 := by rw [hK,thresholdCost,mul_div_cancel₀ _ hv.ne']
  have h := U.loss_bound ha hl hd μ K hf
  rw [he,ENNReal.ofReal_mul hp.le,mul_assoc,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,double_real,
    U.split_offers a d μ B K,add_comm (U.taken ..)] at h
  have ht := U.offer_finite ha hl d μ
  rw [U.split_offers a d μ B K] at ht
  rw [U.split_offers a d μ B K,double_real]
  exact add_le_add le_rfl (ENNReal.le_of_add_le_add_left (ENNReal.add_ne_top.mp ht).2 h)

lemma many_weight (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hC : 0 < C) (hf : Affordable a d B C U) (hK : K = thresholdCost a C U.H) (hc : 0 < c)
    (h : ENNReal.ofReal (c * rarity a U.j) ≤ U.total a d μ) :
    ENNReal.ofReal (c*rate a/2) ≤ ENNReal.ofReal (weight a U.j)*U.taken a d μ B K := by
  have hu := (U.offer_lower ha hl hc.le h).trans (mul_le_mul_right (U.many ha hl hd hC μ hf hK) _)
  rw [mul_left_comm] at hu
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr two_pos).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul two_pos.le,mul_div_cancel₀ _ two_pos.ne']
  exact hu

def massAt (a d : ℝ) (μ : State) (ω : World) (p : Mark) :=
  injection a d U.j (pre a d μ (wipe p.1 ω) p) p.2.2
def supply (a d : ℝ) (μ : State) (B K : ℝ) :=
  counts a fun ω p => flag (U.take a d μ B K ω p)*ENNReal.ofReal (U.massAt a d μ ω p)

lemma massAt_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hd : d ∈ Ioc 0 (small a U.H * weight a U.j)) (hp : U.offer a d μ ω p) :
    U.massAt a d μ ω p ∈ Icc (minor a U.H*weight a U.j) (major a U.H*weight a U.j) :=
  (injection_bounds ha hl hd (pre_nn ..) hp.2.1.1 hp.1.2).2.1

lemma supply_lower (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1)
    (hd : d ∈ Ioc 0 (small a U.H * weight a U.j)) (μ B K) :
    ENNReal.ofReal (minor a U.H)*(ENNReal.ofReal (weight a U.j)*U.taken a d μ B K)
      ≤ U.supply a d μ B K := by
  rw [← mul_assoc,← ENNReal.ofReal_mul (minor_pos (zero_lt_one.trans ha.1) _).le,
    taken,counts,supply,counts,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  by_cases h : U.take a d μ B K ω p
  · rw [yes h,one_mul,mul_one]
    exact ENNReal.ofReal_le_ofReal (U.massAt_bounds ha hl hd h.1).1
  simp [no h]

end Rule
end StableHeat.Selection

