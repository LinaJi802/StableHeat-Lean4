import StableHeat.Count.Tax

/-! Two-point compensation. Only the earlier proposal is conditioned on, and the later score is estimated after the earlier jump. -/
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


namespace Rule
variable (U : Rule)
def trade (a d : ℝ) (μ : State) (B : ℝ) (ω : World) (p q : Mark) :=
  flag (U.offer a d μ ω p) * (flag (U.offer a d μ ω q) * price B (weight a U.j) p q)
lemma mtrade (a d μ B) : jointM (U.trade a d μ B) :=
  (mflag (U.moffer a d μ measurable_fst.fst measurable_fst.snd)).mul
    ((mflag (U.moffer _ _ _ measurable_fst.fst measurable_snd)).mul
      (mprice _ _ measurable_fst.snd measurable_snd))
lemma trade_zero (a d μ B ω) (h : q.1 ≤ p.1) : U.trade a d μ B ω p q = 0 := by
  rw [trade,price_zero _ _ h,mul_zero,mul_zero]
lemma invalid_offer (a d μ ω) (hp : ¬valid a U.j p) : ¬ U.offer a d μ ω p := fun h => hp h.1

lemma trade_single (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (μ B) (hp : valid a U.j p) (_hq : valid a U.j q) (ht : p.1 < q.1) :
    ∀ᵐ ω ∂base a, ENNReal.ofReal (floorValue U.H) *
      U.trade a d μ B (mark a (mark a ω p) q) p q ≤
        price B (weight a U.j) p q *
        (flag (U.offer a d μ ω p)*ENNReal.ofReal (flicker
          (pulse a (grid U.j)*Cut.density a d (post a d μ ω p)
            (q.1-p.1) (future a p.1 ω) q.2.1))) := by
  have hs := zero_lt_one.trans_le (slab_time hp.1).1
  have hz := (radius_pos ..).le.trans (band_size (zero_lt_one.trans ha.1) hl hp.2).1
  filter_upwards [post_jump ha hd μ hs hz,wipe_ae a q.1] with ω R he
  have h := R.density_eq (sub_pos.mpr ht) q.2.1
  rw [add_sub_cancel] at h
  rw [trade,flag_eq (U.offer_before _ _ _ _ ht),flag_eq (U.offer_current ..),
    flag_eq (U.offer_current ..),← h]
  by_cases ho : U.offer a d μ (mark a ω p) q
  · have hv := ho.2
    rw [score,wipe_insert,ite_eq_right ht.ne,he] at hv
    have hh := flicker_lower hv.1.1
    rw [yes ho,one_mul,mul_comm (ENNReal.ofReal _),mul_comm _ (price ..),mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hh) _) _
  rw [no ho,zero_mul,mul_zero,mul_zero]
  exact zero_le

lemma trade_mean (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (μ B p q) :
    ENNReal.ofReal (floorValue U.H) * (∫⁻ ω, U.trade a d μ B (mark a (mark a ω p) q) p q ∂base a)
      ≤ ∫⁻ ω, flag (U.offer a d μ ω p) * tax a d U.j B p (post a d μ ω p) q ∂base a := by
  rcases le_or_gt q.1 p.1 with ht|ht
  · simp [trade_zero _ _ _ _ _ _ ht]
  by_cases hp : valid a U.j p
  · by_cases hq : valid a U.j q
    · have hs := zero_le_one.trans (slab_time hp.1).1
      have hfin : price B (weight a U.j) p q ≠ ∞ := by
        rw [price_eq _ _ ht]; exact ENNReal.ofReal_ne_top
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae (U.trade_single ha hl hd μ B hp hq ht)).trans ?_
      rw [lintegral_const_mul' _ _ hfin,post_mean U a d μ p _ _ hs (pulse_pos a (grid_pos U.j)).le,
        ← lintegral_const_mul' _ _ hfin]
      refine lintegral_mono fun ω => le_of_eq ?_
      rw [tax,yes hq,one_mul,mul_left_comm]
    simp [trade,flag,invalid_offer _ _ _ _ _ hq]
  simp [trade,flag,invalid_offer _ _ _ _ _ hp]

end Rule
end StableHeat.Selection

