import checks.SingleOffer
import checks.RemainingCoins
import checks.RandomRestart

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

lemma event_number (a₀ : ℝ)
    (h : MeasurableSet {z : (World × Coins) × Mark | F₁ z.1.1 z.1.2 z.2}) :
    number a₀ F₁ = counts a₀ (chanceOf F₁) := by
  rw [number_eq _ h]
  refine lintegral_congr fun ω => ?_
  exact lintegral_lintegral_swap
    (f := fun u p => flag (F₁ ω u p))
    (mflag (((measurable_const.prodMk measurable_fst).prodMk measurable_snd) h)).aemeasurable

def freshEvent (i : ℕ) (a : ℝ) (W : Set World) (V : Set Coins)
    (F₁ : World → Coins → Mark → Prop) (ω : World) (u : Coins) (p : Mark) :=
    F₁ ω u p ∧ (future a p.1 ω ∈ W ∧ tailCoins i u ∈ V)

lemma fresh_meas (i) (h : Seen U a d μ F₁) (hW : MeasurableSet W) (hV : MeasurableSet V) :
    MeasurableSet {z : (World × Coins) × Mark |
      freshEvent i a W V F₁ z.1.1 z.1.2 z.2} :=
  h.meas.inter ((((mbins a).comp
    (Manuscript.Details.random_recent measurable_fst.fst measurable_snd.fst)) hW).inter
      (((tail_law i).measurable.comp measurable_fst.snd) hV))

lemma fresh_chance (h : Seen U a d μ F₁)
    (hrank : ∀ ω u p, F₁ ω u p → atRank a U.j i ω p)
    (W : Set World) (hV : MeasurableSet V) (ω p) :
    chanceOf (freshEvent i a W V F₁) ω p =
    chanceOf F₁ ω p * flag (future a p.1 ω ∈ W) * coins V := by
  let F := F₁
  let R := {u | F ω u p}
  have hr : MeasurableSet R := h.event measurable_const measurable_id' measurable_const
  have hp : ∀ u, prefixCoins i u ∈ R ↔ u ∈ R := by
    intro u
    by_cases he : atRank a U.j i ω p
    · have hh := h.reveal ω u p
      rw [he.2] at hh
      exact hh
    exact iff_of_false (mt (hrank _ _ _) he) (mt (hrank _ _ _) he)
  by_cases hw : future a p.1 ω ∈ W
  · simp only [chanceOf,freshEvent,hw,true_and,yes, mul_one]
    rw [flag_integral coins (I := fun u => F₁ ω u p ∧ tailCoins i u ∈ V)
      (hr.inter ((tail_law i).measurable hV)),
      flag_integral coins (I := fun u => F₁ ω u p) hr]
    exact coins_on_prefix hr hV hp
  simp [chanceOf,freshEvent,hw,no]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.event_number
#print axioms StableHeat.Selection.Randomized.fresh_meas
#print axioms StableHeat.Selection.Randomized.fresh_chance

