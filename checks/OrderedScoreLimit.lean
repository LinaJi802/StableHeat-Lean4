import checks.AverageWeakLimit
import checks.ScoreLower

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {Z : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f : ℝ → ℝ} {M : ℕ → ℝ}

lemma before_compact (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hc : 0 < c)
    (hs : Screened (Q a) a L η (canonicalRun ha μ).state (canonicalRun ha μ).field H c)
    (J : ℕ) : ∀ᶠ d in 𝓝[>] (0:ℝ),
      c/4 * rarity a J ≤ priorMean H a L η J μ d := by
  have hh := canonical_average ha hc hs J
  have hl : c/4 * rarity a J < c * rarity a J * (1/2) := by
    linarith only [mul_pos hc (rarity_pos a J)]
  exact (prior_tendsto ha hL H η J μ).eventually (le_mem_nhds (hl.trans_le hh))

theorem after_compact (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (hc : 0 < c)
    (hs : Screened (Q a) a L η (canonicalRun ha μ).state (canonicalRun ha μ).field H c)
    (J : ℕ) :
    ∃ R, StrictMono R ∧ Tendsto R atTop atTop ∧
      (∀ n : ℕ, (∫⁻ v in box, Cut.diffuse v.1 μ (tailBox R n)ᶜ ∂spacetime) ≤
        ENNReal.ofReal (c/4/2 * (Mix.grid J) ^ ρ a (Lambda a) * (2:ℝ)⁻¹ ^ (2*(n+1)))) ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ),
        ENNReal.ofReal (c/8 * rarity a J) ≤ scoreMean (restrictRule H L η J R) a d μ := by
  obtain ⟨R,hR,hR',hb,hi⟩ := dyadic_heat μ (show 0 < c/4 by positivity) a J
  refine ⟨R,hR,hR',hi,?_⟩
  filter_upwards [self_mem_nhdsWithin,before_compact ha hL hc hs J] with d hd he
  have hl := (ENNReal.ofReal_le_ofReal he).trans_eq (prior_eq ha hd μ H L η J)
  have ht := hl.trans (total_change ha hd hb H L η J)
  have hp : 0 < c/8 * rarity a J := mul_pos (by positivity) (rarity_pos ..)
  rw [show c/4/2 = c/8 by ring,show ((c/8 * rarity a J).toNNReal : ℝ≥0∞) =
      ENNReal.ofReal (c/8 * rarity a J) by rfl,
    show c/4 * rarity a J = c/8 * rarity a J + c/8 * rarity a J by ring,
    ENNReal.ofReal_add hp.le hp.le] at ht
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    (by rw [add_comm _ (scoreMean ..)]; exact ht)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.before_compact
#print axioms StableHeat.Selection.Randomized.after_compact

