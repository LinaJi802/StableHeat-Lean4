import StableHeat.Randomized.Coins
import StableHeat.Randomized.Total

/-! Thinning by the uniform assigned to the time rank, and integrating one or two proposals over the coins. -/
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


def offer (U : Rule) (a d : ℝ) (μ : State) (ω : World) (u : Coins) (p : Mark) :=
  eligible a U.j p ∧ u (index a U.j ω p) < chance U a d μ ω p

lemma moffer (U a d μ) (hw : Measurable w) (hu : Measurable g₀) (hp : Measurable P) :
    MeasurableSet {e | offer U a d μ (w e) (g₀ e) (P e)} :=
  (meligible _ _ hp).inter
    (measurableSet_lt (mextract hu (mindex _ _ hw hp)) (mchance U _ _ _ hw hp))

lemma offer_before (U a d μ ω u) (ht : p.1 ≤ q.1) :
    offer U a d μ (mark a ω q) u p ↔ offer U a d μ ω u p := by
  rw [offer,offer,index_insert _ _ _ ht,chance_before _ _ _ _ _ ht]

lemma offer_pos (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) (ho : offer U a d μ ω u p) :
    0 < chance U a d μ ω p := (hu _).1.trans ho.2

lemma offer_prob (hl : Lambda a < 1) (U d μ ω p) :
    (∫⁻ u, flag (offer U a d μ ω u p) ∂coins) = ENNReal.ofReal (chance U a d μ ω p) := by
  rw [flag_integral _ (moffer _ _ _ _ measurable_const measurable_id' measurable_const)]
  by_cases hp : eligible a U.j p
  · simp only [offer,and_iff_right hp]
    exact below _ (chance_le hl ..)
  simp [offer,hp,chance_zero _ _ _ _ hp]

lemma offer_pair (hl : Lambda a < 1) (h : Candidates a U.j ω S)
    (hp : p ∈ S) (hq : q ∈ S) (ht : p.1 < q.1) (d μ) :
    (∫⁻ u, flag (offer U a d μ ω u p) * flag (offer U a d μ ω u q) ∂coins) =
    ENNReal.ofReal (chance U a d μ ω p) * ENNReal.ofReal (chance U a d μ ω q) := by
  simp_rw [← flag_and]
  rw [flag_integral _ (I := fun u => offer U a d μ ω u p ∧ offer U a d μ ω u q) ((moffer U a d μ measurable_const measurable_id' measurable_const).inter
    (moffer U a d μ measurable_const measurable_id' measurable_const))]
  simp only [offer,and_iff_right (h.hit hp),and_iff_right (h.hit hq)]
  exact below_pair (h.index_lt hp ht).ne (chance_le hl ..) (chance_le hl ..)

def actual (U : Rule) (a d : ℝ) (μ : State) (B : ℝ) (ω : World) (u : Coins) (p q : Mark) :=
  flag (offer U a d μ ω u p) * (flag (offer U a d μ ω u q) * price B (weight a U.j) p q)

lemma mactual (U a d μ B) (hw : Measurable w) (hu : Measurable g₀) (hp : Measurable P)
    (hq : Measurable Q) :
    Measurable (fun e => actual U a d μ B (w e) (g₀ e) (P e) (Q e)) :=
  (mflag (moffer _ _ _ _ hw hu hp)).mul
    ((mflag (moffer _ _ _ _ hw hu hq)).mul (mprice _ _ hp hq))

lemma price_finite (B b p q) : price B b p q ≠ ∞ :=
  ENNReal.mul_ne_top (flag_fin _) ENNReal.ofReal_ne_top

lemma actual_mean (hl : Lambda a < 1) (h : Candidates a U.j ω S)
    (hp : p ∈ S) (hq : q ∈ S) (d μ B) :
    (∫⁻ u, actual U a d μ B ω u p q ∂coins) = trade U a d μ B ω p q := by
  rcases le_or_gt q.1 p.1 with ht|ht
  · simp [actual,trade,price_zero _ _ ht]
  unfold actual trade
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const' _ _ (price_finite _ _ _ _),offer_pair hl h hp hq ht]

end Randomized
end StableHeat.Selection

