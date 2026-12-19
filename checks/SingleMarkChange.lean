import checks.AllRealAges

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


open Selection.Randomized

lemma same_branches (ha : 0 < a) (hp : eligible a j p)
    (hr : mark a (wipe p.1 ω) p = ω) (d μ) :
    branches a d μ j (replaceOne a j ω p) (mate a j p) = branches a d μ j ω p := by
  have he := congrArg (wipe p.1) hr
  rw [wipe_current] at he
  have hw : wipe (mate a j p).1 (replaceOne a j ω p) = wipe p.1 ω :=
    (wipe_current ..).trans he
  obtain ⟨h₁,h₂,_⟩ := full_pair ha hp
  rw [branches,branches,hw]
  unfold curve
  rw [h₁,h₂]
  rfl

lemma one_point_changed (hr : mark a (wipe p.1 ω) p = ω) (j) :
    N (replaceOne a j ω p) + Measure.dirac p = N ω + Measure.dirac (mate a j p) := by
  have he := congrArg (fun w => N w) hr
  change N (mark a (wipe p.1 ω) p) = _ at he
  rw [add_N] at he
  rw [replaceOne,add_N,← he,add_right_comm]

lemma exact_change (ha : 0 < a) (h : Candidates a j ω S) (hp : p ∈ S)
    (hi : index a j ω p = i) (hr : mark a (wipe p.1 ω) p = ω)
    {V : Finset Mark} (hv : Candidates a j (turn a j i ω) V) :
    turn a j i (turn a j i ω) = ω ∧
    occurs a j i (turn a j i ω) ∧
    pick a j i (turn a j i ω) = mate a j p := by
  have hh := h.hit hp
  have ht := h.turn_eq hp hi
  rw [ht] at hv ⊢
  have hm := replace_mem ha hh hv
  have hk : index a j (replaceOne a j ω p) (mate a j p) = i := by
    rw [index_replace _ _ hr hh (mate_eligible ha hh),
      index_time _ _ _ (p := mate a j p) (q := p) rfl,hi]
  exact ⟨(hv.turn_eq hm hk).trans (replace_twice ha hh hr),
    (hv.occurs_iff i).mpr ⟨_,hm,hk⟩,hv.pick_eq hm hk⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.same_branches
#print axioms StableHeat.Cut.Ranked.one_point_changed
#print axioms StableHeat.Cut.Ranked.exact_change

