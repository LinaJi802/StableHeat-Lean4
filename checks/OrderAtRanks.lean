import checks.TurnByConditioning
import checks.ShortIntervalAtRanks
import checks.RankedEvents

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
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

lemma order_replaced (ha : 0 < a) (hd : 0 ≤ d) (hp : eligible a j p)
    (hr : mark a (wipe p.1 ω) p = ω)
    (hw : Good a d μ ω) (hv : Good a d μ (replaceOne a j ω p)) :
    ∀ t, Ordered (branches a d μ j ω p t) := by
  have hw' : Good a d μ (mark a (wipe p.1 ω) p) := by rwa [hr]
  have hv' : Good a d μ (mark a (wipe p.1 ω) (mate a j p)) := hv
  rcases (full_pair ha hp).2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact full_order ha hd hp (h₁ ▸ hw') (h₂ ▸ hv')
  exact full_order ha hd hp (h₂ ▸ hv') (h₁ ▸ hw')

def InOrder (a d : ℝ) (μ : State) (j : ℕ) (o : Outcome) :=
  ∀ i, occurs a j i o.1 → ∀ t, Ordered (branches a d μ j o.1 (slot a j i o) t)

lemma order_at_ranks (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ j) :
    ∀ᵐ o ∂sample a, InOrder a d μ j o := by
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
  exact order_replaced (zero_lt_one.trans ha.1) hd.le (h.hit hp) (hr S h p hp) hw hw'

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.order_replaced
#print axioms StableHeat.Cut.Ranked.order_at_ranks

