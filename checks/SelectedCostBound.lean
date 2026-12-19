import checks.WeightedRestart

noncomputable section
namespace StableHeat.Selection.Randomized
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {e : ℕ → ℝ}

local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}

open Function (uncurry)
variable {K T G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}


variable {F : World → Coins → Mark → Prop}

namespace Seen
variable (h : Seen U a d μ F)
include h

theorem scaled_fee (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hf : Affordable a d B C (widened U)) :
    ENNReal.ofReal (floorValue (relax U.H)) * weightedFee U a d μ B F ≤
      ENNReal.ofReal (2*C*rate a) * number a F := by
  rw [h.fees_eq_pairs ha hl,pairs_eq _ (h.joint B)
    (fun _ _ => by simp [weightedPair,price_zero _ _ le_rfl]),h.number_eq_counts,
    counts_eq _ h.chance_meas,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (2*C*rate a)) _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono (h.weighted_mean ha hd B p)).trans ?_
  have hm : Measurable (fun z : Mark × World =>
      chanceOf F (mark a z.2 p) p * tax a d U.j B p (post a d μ z.2 p) z.1) :=
    (h.chance_meas.comp ((madd _ measurable_snd measurable_const).prodMk measurable_const)).mul
      (mtax _ _ _ _ _ (mpost _ _ _ measurable_snd measurable_const) measurable_fst)
  rw [lintegral_lintegral_swap (f := fun q ω => chanceOf F (mark a ω p) p *
    tax a d U.j B p (post a d μ ω p) q) hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [(widened U).score_eq a d μ p.1] with ω he
  have hb := h.chance_le hl (mark a ω p) p
  rw [chance_current] at hb
  rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb),
    mul_comm (ENNReal.ofReal (2*C*rate a))]
  by_cases hh : 0 < chance U a d μ ω p
  · obtain ⟨hp,hs⟩ := chance_pos hh
    have hi := (he p.2.1).mp hs
    exact mul_le_mul_right (hf _ hi.2 p hp _ (pre_nn ..) hi) _
  rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hh)] at hb
  simp [nonpos_iff_eq_zero.mp hb]

end Seen

def feeCap (a C : ℝ) (U : Rule) := 2*C*rate a / floorValue (relax U.H)

lemma feeCap_pos (ha : a ∈ Ioo (1:ℝ) 2) (hC : 0 < C) (U) : 0 < feeCap a C U :=
  div_pos (mul_pos (mul_pos two_pos hC) (rate_pos ha)) (floorValue_pos _)

theorem Seen.fee_bound (h : Seen U a d μ F) (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Lambda a < 1) (hd : 0 < d) (hf : Affordable a d B C (widened U)) :
    weightedFee U a d μ B F ≤ ENNReal.ofReal (feeCap a C U) * number a F := by
  have hp := floorValue_pos (relax U.H)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul hp.le,feeCap,mul_div_cancel₀ _ hp.ne']
  exact h.scaled_fee ha hl hd hf

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Seen.scaled_fee
#print axioms StableHeat.Selection.Randomized.feeCap_pos
#print axioms StableHeat.Selection.Randomized.Seen.fee_bound

