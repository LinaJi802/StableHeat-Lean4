import StableHeat.Randomized.Involution

/-! Current acceptance and earlier decisions are invariant. No assumption is imposed on the later decisions. -/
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
variable {K G m : ℝ} {U : Rule} {E : Type*} [MeasurableSpace E]
  {w : E → World} {P Q : E → Mark} {I : E → Prop} {X : World → Mark → ℝ≥0∞}
  {Y : World → Mark → Mark → ℝ≥0∞}

namespace Randomized
variable {S V : Finset Mark} {n l₀ : ℕ} {v : ℝ}
variable {u u' : Coins} {g₀ : E → Coins}

lemma stage_before (U a d μ B K ω u n) (ht : p.1 ≤ q.1) :
    stage U a d μ B K (mark a ω q) u n p ↔ stage U a d μ B K ω u n p := by
  induction n generalizing p with
  | zero => simp [stage]
  | succ n ih =>
    rw [stage,stage,offer_before _ _ _ _ _ _ ht,add_N,lintegral_add_measure,lintegral_dirac,
      price_zero _ _ ht,mul_zero,add_zero]
    have he : (∫⁻ r, flag (stage U a d μ B K (mark a ω q) u n r)*
          price B (weight a U.j) r p ∂N ω) =
        ∫⁻ r, flag (stage U a d μ B K ω u n r)*price B (weight a U.j) r p ∂N ω := by
      refine lintegral_congr fun r => ?_
      rcases lt_or_ge r.1 p.1 with h|h
      · rw [flag_eq (ih (h.le.trans ht))]
      rw [price_zero _ _ h,mul_zero,mul_zero]
    rw [he]

lemma accepted_before (U a d μ B K ω u) (ht : p.1 ≤ q.1) :
    accepted U a d μ B K (mark a ω q) u p ↔ accepted U a d μ B K ω u p := by
  rw [accepted,accepted,index_insert _ _ _ ht,stage_before _ _ _ _ _ _ _ _ _ ht]

lemma accepted_mate (ha : 0 < a) (hp : eligible a U.j p) (d μ B K ω u) :
    accepted U a d μ B K ω u (mate a U.j p) ↔ accepted U a d μ B K ω u p := by
  rw [accepted,accepted,stage,stage,offer,offer,and_iff_right hp,
    and_iff_right (mate_eligible ha hp),chance,chance,ite_eq_left hp,
    ite_eq_left (mate_eligible ha hp)]
  rfl

lemma accepted_replace (ha : 0 < a) (hp : eligible a U.j p)
    (hr : mark a (wipe p.1 ω) p = ω) (d μ B K u) :
    accepted U a d μ B K (replaceOne a U.j ω p) u (mate a U.j p) ↔
    accepted U a d μ B K ω u p := by
  have he := accepted_before U a d μ B K (wipe p.1 ω) u (p := p) (q := p) le_rfl
  rw [hr] at he
  rw [replaceOne,accepted_before _ _ _ _ _ _ _ _ le_rfl,accepted_mate ha hp,he]

lemma earlier_replace (hr : mark a (wipe p.1 ω) p = ω) (ht : q.1 ≤ p.1) (U d μ B K u) :
    accepted U a d μ B K (replaceOne a U.j ω p) u q ↔ accepted U a d μ B K ω u q := by
  have he := accepted_before U a d μ B K (wipe p.1 ω) u ht
  rw [hr] at he
  exact (accepted_before U a d μ B K (wipe p.1 ω) u
    (q := mate a U.j p) ht).trans he.symm

theorem invariant (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule) (d μ B K i) :
    ∀ᵐ v ∂sample a, ∀ p, atRank a U.j i v.1 p → N v.1 {p} = 1 →
      let v' := T a U.j i v
      (accepted U a d μ B K v'.1 v'.2 (mate a U.j p) ↔ accepted U a d μ B K v.1 v.2 p) ∧
      ∀ q, q.1 < p.1 → (accepted U a d μ B K v'.1 v'.2 q ↔ accepted U a d μ B K v.1 v.2 q) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (candidates ha U.j),
    Measure.quasiMeasurePreserving_fst.ae (candidates_restore a U.j)] with v hw hr p hp hn
  obtain ⟨S,h⟩ := hw
  have hm := (h.mem p).mpr ⟨hp.1,hn⟩
  have he := hr S h p hm
  simp only [T,Prod.map_fst,Prod.map_snd,id_eq,h.turn_eq hm hp.2]
  exact ⟨accepted_replace (zero_lt_one.trans ha.1) hp.1 he _ _ _ _ _,
    fun _ ht => earlier_replace he ht.le _ _ _ _ _ _⟩

end Randomized
end StableHeat.Selection

