import StableHeat.Count.Trade

/-! Double counting the total cost, first by rejection and then by the earlier proposal. -/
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
lemma trade_total (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (μ) (hf : Affordable a d B C U) :
    ENNReal.ofReal (floorValue U.H)*pairs a (U.trade a d μ B) ≤
      ENNReal.ofReal (C*rate a)*U.offered a d μ := by
  rw [pairs_eq _ (U.mtrade a d μ B) (fun _ _ => U.trade_zero _ _ _ _ _ le_rfl),offered,
    counts_eq _ (X := fun ω p => flag (U.offer a d μ ω p))
      (mflag (U.moffer a d μ measurable_fst measurable_snd)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (C*rate a)) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono (U.trade_mean ha hl hd μ B p)).trans ?_
  have hm : Measurable (fun z : Mark × World =>
      flag (U.offer a d μ z.2 p)*tax a d U.j B p (post a d μ z.2 p) z.1) :=
    (mflag (U.moffer _ _ _ measurable_snd measurable_const)).mul
      (mtax _ _ _ _ _ (mpost _ _ _ measurable_snd measurable_const) measurable_fst)
  rw [lintegral_lintegral_swap (f := fun q ω =>
        flag (U.offer a d μ ω p)*tax a d U.j B p (post a d μ ω p) q) hm.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [U.score_eq a d μ p.1] with ω he
  rw [lintegral_const_mul' _ _ (flag_fin _),flag_eq (U.offer_current ..)]
  by_cases h : U.offer a d μ ω p
  · rw [yes h,one_mul,mul_one]
    have hh := (he p.2.1).mp h.2
    exact hf _ hh.2 p h.1 _ (pre_nn ..) hh
  simp [no h]

lemma trade_min (a d μ B K) :
    ENNReal.ofReal K * U.rejected a d μ B K ≤ pairs a (U.trade a d μ B) := by
  rw [rejected,counts,pairs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  have hm : Measurable (uncurry (U.trade a d μ B ω)) :=
    (U.mtrade a d μ B).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_mono fun q => ?_
  by_cases h : U.lost a d μ B K ω q
  · rw [yes h,mul_one]
    refine h.2.le.trans (lintegral_mono fun p => ?_)
    rw [trade,yes h.1,one_mul]
  simp [no h]

lemma loss_bound (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (μ K) (hf : Affordable a d B C U) :
    ENNReal.ofReal (floorValue U.H*K)*U.rejected a d μ B K ≤
      ENNReal.ofReal (C*rate a)*U.offered a d μ := by
  rw [ENNReal.ofReal_mul (floorValue_pos ..).le,mul_assoc]
  exact (mul_le_mul_right (U.trade_min _ _ _ _ _) _).trans (U.trade_total ha hl hd μ hf)

end Rule
end StableHeat.Selection

