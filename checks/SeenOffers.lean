import checks.CoinHistory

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

/-- A measurable choice of proposed points, allowed to depend on the noise through
that arrival and on all the uniforms revealed up to and including it. -/
structure Seen (U : Rule) (a d : ℝ) (μ : State) (F : World → Coins → Mark → Prop) : Prop where
  meas : MeasurableSet {v : (World × Coins) × Mark | F v.1.1 v.1.2 v.2}
  offer : ∀ {ω u p}, F ω u p → Randomized.offer U a d μ ω u p
  past : ∀ ω u {p q : Mark}, p.1 < q.1 → (F (mark a ω q) u p ↔ F ω u p)
  reveal : ∀ ω u p, F ω (prefixCoins (index a U.j ω p) u) p ↔ F ω u p

def chanceOf (F : World → Coins → Mark → Prop) (ω : World) (p : Mark) :=
  ∫⁻ u, flag (F ω u p) ∂coins

lemma seen_all (U a d μ) : Seen U a d μ (offer U a d μ) := by
  refine ⟨moffer _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd,
    fun h => h,fun ω u _ _ ht => offer_before _ _ _ _ _ _ ht.le,fun ω u p => ?_⟩
  simp [offer,prefixCoins]

namespace Seen
variable (h : Seen U a d μ F)
include h

lemma event (hw : Measurable w) (hu : Measurable g₀) (hp : Measurable P) :
    MeasurableSet {e | F (w e) (g₀ e) (P e)} := ((hw.prodMk hu).prodMk hp) h.meas

lemma chance_meas : Measurable (uncurry (chanceOf F)) :=
  (mflag (h.event measurable_fst.fst measurable_snd measurable_fst.snd)).lintegral_prod_right'

lemma chance_past (p : Mark) :
    Measurable[flow a p.1] (fun ω => chanceOf F (mark a ω p) p) := by
  apply past_map (h.chance_meas.comp ((madd _ measurable_id' measurable_const).prodMk measurable_const))
  intro ω q ht
  change chanceOf F (mark a (mark a ω q) p) p = chanceOf F (mark a ω p) p
  rw [mark_comm]
  exact lintegral_congr fun u => flag_eq (h.past _ u ht)

lemma chance_le (hl : Lambda a < 1) (ω p) :
    chanceOf F ω p ≤ ENNReal.ofReal (chance U a d μ ω p) := by
  rw [← offer_prob hl]
  refine lintegral_mono fun u => ?_
  by_cases hf : F ω u p
  · rw [yes hf,yes (h.offer hf)]
  rw [no hf]
  exact zero_le

end Seen

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.seen_all
#print axioms StableHeat.Selection.Randomized.Seen.chance_meas
#print axioms StableHeat.Selection.Randomized.Seen.chance_past
#print axioms StableHeat.Selection.Randomized.Seen.chance_le

