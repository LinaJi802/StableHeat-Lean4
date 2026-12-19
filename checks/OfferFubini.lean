import checks.MarkedCosts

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

lemma unsupported (hn : ¬eligible a U.j p) (ω) : chanceOf F ω p = 0 := by
  have hu (u) : ¬ F ω u p := fun hf => hn (h.offer hf).1
  simp [chanceOf,hu,no]

lemma number_eq_counts (a₀ : ℝ) : number a₀ F = counts a₀ (chanceOf F) := by
  rw [number_eq _ h.meas]
  refine lintegral_congr fun ω => ?_
  exact lintegral_lintegral_swap
    (f := fun u p => flag (F ω u p))
    (mflag (h.event measurable_const measurable_fst measurable_snd)).aemeasurable

lemma fee_average (hl : Lambda a < 1) (hc : Candidates a U.j ω S) (B) :
    (∫⁻ u, ∫⁻ p, flag (F ω u p) * runningCost U a d μ B ω u p ∂N ω ∂coins) =
      ∫⁻ p, ∫⁻ q, weightedPair U a d μ B F ω p q ∂N ω ∂N ω := by
  have hm : Measurable (fun z : Coins × Mark =>
      flag (F ω z.1 z.2) * runningCost U a d μ B ω z.1 z.2) :=
    (mflag (h.event measurable_const measurable_fst measurable_snd)).mul
      (running_meas _ _ _ _ _ measurable_const measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap (f := fun u p => flag (F ω u p) *
    runningCost U a d μ B ω u p) hm.aemeasurable]
  have hx (p : Mark) (hu : (∫⁻ u, flag (F ω u p) *
      runningCost U a d μ B ω u p ∂coins) ≠ 0) : eligible a U.j p := by
    by_contra hn
    have h₁ (u) := no (show ¬F ω u p from fun hf => hn (h.offer hf).1)
    exact hu (by simp [h₁])
  have hy (p : Mark) (hu : (∫⁻ q, weightedPair U a d μ B F ω p q ∂N ω) ≠ 0) :
      eligible a U.j p := by
    by_contra hn
    exact hu (by simp [weightedPair,h.unsupported hn])
  rw [hc.total hx,hc.total hy]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp_rw [running_sum hc,Finset.mul_sum]
  rw [lintegral_finsetSum _ (f := fun q u => flag (F ω u p) *
        (flag (Randomized.offer U a d μ ω u q) * price B (weight a U.j) p q))
    (fun _ _ => (mflag (h.event measurable_const measurable_id' measurable_const)).mul
      ((mflag (moffer _ _ _ _ measurable_const measurable_id' measurable_const)).mul measurable_const)),
      hc.total]
  · exact Finset.sum_congr rfl fun _ hq => h.average_pair hl hc hp hq B
  intro q hq
  exact of_not_not fun hn => hq (by simp [weightedPair,chance_zero _ _ _ _ hn])

theorem fees_eq_pairs (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (B) :
    weightedFee U a d μ B F = pairs a (weightedPair U a d μ B F) := by
  rw [weightedFee,sample,lintegral_prod _ (mN measurable_fst
    (F := fun v : World × Coins => fun p => flag (F v.1 v.2 p) * runningCost U a d μ B v.1 v.2 p)
    ((mflag h.meas).mul
      (running_meas _ _ _ _ _ measurable_fst.fst measurable_fst.snd measurable_snd))).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [candidates ha U.j] with ω hw
  obtain ⟨S,hc⟩ := hw
  exact h.fee_average hl hc B

end Seen

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Seen.number_eq_counts
#print axioms StableHeat.Selection.Randomized.Seen.fee_average
#print axioms StableHeat.Selection.Randomized.Seen.fees_eq_pairs

