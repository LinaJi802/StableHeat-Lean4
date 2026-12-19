import StableHeat.Randomized.Offer

/-! Measurable finite-depth evaluations of the greedy recursion and of rejections. -/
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


def stage (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (ω : World) (u : Coins) :
    ℕ → Mark → Prop
  | 0, _ => False
  | n+1, p => offer U a d μ ω u p ∧
    (∫⁻ q, flag (stage U a d μ B K ω u n q)*price B (weight a U.j) q p ∂N ω) ≤ ENNReal.ofReal K

def accepted (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (ω : World) (u : Coins) (p : Mark) :=
  stage U a d μ B K ω u (index a U.j ω p+1) p

def rejected (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (ω : World) (u : Coins) (p : Mark) :=
  offer U a d μ ω u p ∧ ¬accepted U a d μ B K ω u p

def spent (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (ω : World) (u : Coins) (p : Mark) :=
  ∫⁻ q, flag (accepted U a d μ B K ω u q)*price B (weight a U.j) q p ∂N ω

lemma stage_offer (h : stage U a d μ B K ω u n p) : offer U a d μ ω u p := by
  cases n with
  | zero => exact h.elim
  | succ n => exact h.1

lemma accepted_offer (h : accepted U a d μ B K ω u p) : offer U a d μ ω u p :=
  stage_offer h

lemma mstage (U a d μ B K n) (hw : Measurable w) (hu : Measurable g₀) (hp : Measurable P) :
    MeasurableSet {e | stage U a d μ B K (w e) (g₀ e) n (P e)} := by
  induction n generalizing E with
  | zero => simp [stage]
  | succ n ih =>
    simp only [stage,ofPred_and]
    refine (moffer _ _ _ _ hw hu hp).inter (measurableSet_le ?_ measurable_const)
    exact mN hw (F := fun e q =>
      flag (stage U a d μ B K (w e) (g₀ e) n q)*price B (weight a U.j) q (P e))
        ((mflag (ih (hw.comp measurable_fst) (hu.comp measurable_fst) measurable_snd)).mul
          (mprice _ _ measurable_snd (hp.comp measurable_fst)))

lemma maccepted (U a d μ B K) (hw : Measurable w) (hu : Measurable g₀) (hp : Measurable P) :
    MeasurableSet {e | accepted U a d μ B K (w e) (g₀ e) (P e)} := by
  have he : {e | accepted U a d μ B K (w e) (g₀ e) (P e)} =
      ⋃ n : ℕ, {e | index a U.j (w e) (P e) = n} ∩
        {e | stage U a d μ B K (w e) (g₀ e) (n+1) (P e)} := by
    ext e
    simp [accepted]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    ((mindex _ _ hw hp) (measurableSet_singleton n)).inter (mstage _ _ _ _ _ _ _ hw hu hp)

lemma mrejected (U a d μ B K) (hw : Measurable w) (hu : Measurable g₀) (hp : Measurable P) :
    MeasurableSet {e | rejected U a d μ B K (w e) (g₀ e) (P e)} :=
  (moffer _ _ _ _ hw hu hp).inter ((maccepted _ _ _ _ _ _ hw hu hp).compl)

lemma split (U a d μ B K ω u p) :
    flag (offer U a d μ ω u p) =
      flag (accepted U a d μ B K ω u p)+flag (rejected U a d μ B K ω u p) := by
  by_cases h : accepted U a d μ B K ω u p
  · simp [flag,accepted_offer h,h,rejected]
  rw [no h,zero_add,rejected,and_iff_left h]

end Randomized
end StableHeat.Selection

