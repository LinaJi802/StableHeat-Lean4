import checks.ConditionAtFirst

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



def discarded (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) :=
  ENNReal.ofReal (weight a U.j) * number a (rejected U a d μ B K)

def pairWeight (U : Rule) (a d : ℝ) (μ : State) (B : ℝ) :=
  ENNReal.ofReal (weight a U.j) * weightedFee U a d μ B (offer U a d μ)

lemma rejection_fee (ha : a ∈ Ioo (1:ℝ) 2) (U d μ B K) :
    ENNReal.ofReal K * number a (rejected U a d μ B K) ≤
      weightedFee U a d μ B (offer U a d μ) := by
  rw [number,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j)] with v hv
  obtain ⟨S,hc⟩ := hv
  exact (hc.rejected_bound d μ B K v.2).trans_eq (actual_sum hc d μ B v.2).symm

theorem rejection_chain (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hf : Affordable a d B C (widened U)) (μ K) :
    ENNReal.ofReal K * discarded U a d μ B K ≤ pairWeight U a d μ B ∧
      pairWeight U a d μ B ≤ ENNReal.ofReal (feeCap a C U) * proposedWeight U a d μ := by
  rw [discarded,pairWeight,proposedWeight,mul_left_comm (ENNReal.ofReal K),
    mul_left_comm (ENNReal.ofReal (feeCap a C U))]
  exact ⟨mul_le_mul_right (rejection_fee ha _ _ _ _ _) _,
    mul_le_mul_right (by_conditioning ha hl hd hf μ) _⟩

theorem half_survive (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hd : 0 < d)
    (hC : 0 < C) (hf : Affordable a d B C (widened U))
    (hk : 2 * feeCap a C U < K) (μ) :
    proposedWeight U a d μ ≤ ENNReal.ofReal 2 *
      (ENNReal.ofReal (weight a U.j) * number a (accepted U a d μ B K)) := by
  have hp := feeCap_pos ha hC U
  obtain ⟨h₁,h₂⟩ := rejection_chain ha hl hd hf μ K
  have h := (mul_le_mul_left (ENNReal.ofReal_le_ofReal hk.le) _).trans (h₁.trans h₂)
  rw [mul_comm 2,ENNReal.ofReal_mul hp.le,mul_assoc,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    double_real,discarded,proposedWeight,number_proposed ha hl,
    split_offers ha hl U d μ B K,mul_add,add_comm (ENNReal.ofReal (weight a U.j) *
      number a (accepted U a d μ B K))] at h
  have ht := propose_finite ha U d μ
  rw [split_offers ha hl U d μ B K] at ht
  rw [proposedWeight,number_proposed ha hl,split_offers ha hl U d μ B K,mul_add,double_real]
  exact add_le_add le_rfl (ENNReal.le_of_add_le_add_left
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mp ht).2) h)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.rejection_fee
#print axioms StableHeat.Selection.Randomized.rejection_chain
#print axioms StableHeat.Selection.Randomized.half_survive

