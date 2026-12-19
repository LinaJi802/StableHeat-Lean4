import StableHeat.Randomized.Post

/-! Two-point compensation with real proposal probabilities and an exact restart at the earlier point. -/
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

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}


def trade (U : Rule) (a d : ℝ) (μ : State) (B : ℝ) (ω : World) (p q : Mark) :=
  ENNReal.ofReal (chance U a d μ ω p) *
    (ENNReal.ofReal (chance U a d μ ω q) * price B (weight a U.j) p q)
lemma mtrade (U a d μ B) : jointM (trade U a d μ B) :=
  (mchance U a d μ measurable_fst.fst measurable_fst.snd).ennreal_ofReal.mul
    ((mchance U a d μ measurable_fst.fst measurable_snd).ennreal_ofReal.mul
      (mprice _ _ measurable_fst.snd measurable_snd))
lemma trade_zero (U a d μ B ω) (h : q.1 ≤ p.1) : trade U a d μ B ω p q = 0 := by
  rw [trade,price_zero _ _ h,mul_zero,mul_zero]

lemma weighted_lower (U a d μ ω q) (h : wipe q.1 ω = ω) :
    ENNReal.ofReal (floorValue (relax U.H)) * ENNReal.ofReal (chance U a d μ ω q) ≤
    ENNReal.ofReal (proposalRate a U.j) *
      ENNReal.ofReal (flicker (pulse a (grid U.j)*Cut.density a d μ q.1 ω q.2.1)) := by
  by_cases ho : 0 < chance U a d μ ω q
  · have hv := (chance_pos ho).2
    rw [Rule.score,h] at hv
    rw [mul_comm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (chance_range ..).2)
      (ENNReal.ofReal_le_ofReal (flicker_lower hv.1.1))
  rw [ENNReal.ofReal_of_nonpos (le_of_not_gt ho),mul_zero]
  exact zero_le

lemma trade_single (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (U : Rule) (μ B) (hp : eligible a U.j p) (ht : p.1 < q.1) :
    ∀ᵐ ω ∂base a, ENNReal.ofReal (floorValue (relax U.H)) *
      trade U a d μ B (mark a (mark a ω p) q) p q ≤
        (ENNReal.ofReal (proposalRate a U.j) * price B (weight a U.j) p q) *
        (ENNReal.ofReal (chance U a d μ ω p)*ENNReal.ofReal (flicker
          (pulse a (grid U.j)*Cut.density a d (post a d μ ω p)
            (q.1-p.1) (future a p.1 ω) q.2.1))) := by
  have hs := zero_lt_one.trans_le (box_time hp.1).1
  have hz := (radius_pos ..).le.trans
    ((fullBand_eq (zero_lt_one.trans ha.1) U.j) ▸ hp.2 :
      p.2.2 ∈ Ico (radius a U.j) (2*radius a U.j)).1
  filter_upwards [post_jump ha hd μ hs hz,wipe_ae a q.1] with ω R he
  have h := R.density_eq (sub_pos.mpr ht) q.2.1
  rw [add_sub_cancel] at h
  rw [trade,chance_before _ _ _ _ _ ht.le,chance_current,chance_current,← h]
  have hh := weighted_lower U a d μ (mark a ω p) q (by rw [wipe_insert,ite_eq_right ht.ne,he])
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right (mul_le_mul_right hh
    (price B (weight a U.j) p q)) (ENNReal.ofReal (chance U a d μ ω p))).trans_eq ?_)
  · ac_rfl
  · ac_rfl

lemma trade_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (U : Rule) (μ B p q) :
    ENNReal.ofReal (floorValue (relax U.H)) *
      (∫⁻ ω, trade U a d μ B (mark a (mark a ω p) q) p q ∂base a) ≤
    ∫⁻ ω, ENNReal.ofReal (chance U a d μ ω p) * tax a d U.j B p (post a d μ ω p) q ∂base a := by
  rcases le_or_gt q.1 p.1 with ht|ht
  · simp [trade_zero _ _ _ _ _ _ ht]
  by_cases hp : eligible a U.j p
  · by_cases hq : eligible a U.j q
    · have hs := zero_le_one.trans (box_time hp.1).1
      have hfin : ENNReal.ofReal (proposalRate a U.j) * price B (weight a U.j) p q ≠ ∞ := by
        rw [price_eq _ _ ht]; finiteness
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae (trade_single ha hd U μ B hp ht)).trans ?_
      rw [lintegral_const_mul' _ _ hfin,post_mean U a d μ p _ _ hs (pulse_pos a (grid_pos U.j)).le,
        ← lintegral_const_mul' _ _ hfin]
      refine lintegral_mono fun ω => le_of_eq ?_
      rw [tax,yes hq,one_mul]
      ac_rfl
    simp [trade,chance_zero _ _ _ _ hq]
  simp [trade,chance_zero _ _ _ _ hp]

end Randomized
end StableHeat.Selection

