import checks.SimultaneousRanks
import checks.LiteralSuccess

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}


lemma regular_replaced (ha : 0 < a) (hd : 0 ≤ d) (hp : eligible a j p)
    (hr : mark a (wipe p.1 ω) p = ω)
    (hw : Good a d μ ω) (hv : Good a d μ (replaceOne a j ω p)) :
    regularPair (branches a d μ j ω p) := by
  have hw' : Good a d μ (mark a (wipe p.1 ω) p) := by rwa [hr]
  have hv' : Good a d μ (mark a (wipe p.1 ω) (mate a j p)) := hv
  rcases (full_pair ha hp).2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact curve_regular ha hd (positive_time hp).le (h₁ ▸ hw') (h₂ ▸ hv')
  exact curve_regular ha hd (positive_time hp).le (h₂ ▸ hv') (h₁ ▸ hw')

def RegularAtRanks (a d : ℝ) (μ : State) (j : ℕ) (o : Outcome) :=
  ∀ i, occurs a j i o.1 → regularPair (branches a d μ j o.1 (slot a j i o))

lemma regular_at_ranks (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ j) :
    ∀ᵐ o ∂sample a, RegularAtRanks a d μ j o := by
  have ht : ∀ᵐ w ∂base a, ∀ i, Good a d μ (turn a j i w) :=
    ae_all_iff.mpr fun i => (turn_by_conditioning ha j i).quasiMeasurePreserving.ae (good ha hd μ)
  filter_upwards [good_list ha j,
    Measure.quasiMeasurePreserving_fst.ae (candidates_restore a j),
    Measure.quasiMeasurePreserving_fst.ae (good ha hd μ),
    Measure.quasiMeasurePreserving_fst.ae ht] with o hv hr hw hw' i hi
  obtain ⟨S,h⟩ := hv
  obtain ⟨p,hp,he⟩ := (h.occurs_iff i).mp hi
  specialize hw' i
  rw [h.turn_eq hp he] at hw'
  rw [slot,h.pick_eq hp he]
  exact regular_replaced (zero_lt_one.trans ha.1) hd.le (h.hit hp) (hr S h p hp) hw hw'


def actualSuccess (U : Rule) (a d : ℝ) (μ : State) (B K : ℝ) (H : Target) (i : ℕ)
    (o : Outcome) :=
  o ∈ singleAccepted U a d μ B K i ∧
    all_times H U.j (slot a U.j i o).2.1 (branches a d μ U.j o.1 (slot a U.j i o))

theorem actual_at_ranks (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (U : Rule) (μ B K H) :
    ∀ᵐ o ∂sample a, ∀ i, rankHit U a d μ B K H i o ↔ actualSuccess U a d μ B K H i o := by
  filter_upwards [regular_at_ranks ha hd μ U.j,order_at_ranks ha hd μ U.j]
    with o hr ho i
  constructor
  · rintro ⟨hi,ha',h⟩
    exact ⟨⟨hi,ha'⟩,(all_times_iff (hr i hi) (ho i hi)).mp h⟩
  rintro ⟨⟨hi,ha'⟩,h⟩
  exact ⟨hi,ha',(all_times_iff (hr i hi) (ho i hi)).mpr h⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.regular_replaced
#print axioms StableHeat.Cut.Ranked.regular_at_ranks
#print axioms StableHeat.Cut.Ranked.actual_at_ranks

