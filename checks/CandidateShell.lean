import checks.CompleteTrace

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

/-- The first shell includes the endpoint one and all larger
distances. Every other shell includes its left endpoint only. -/
def shellAt (l : ℕ) (p q : Mark) :=
  grid l ≤ sep p q ∧ (l = 0 ∨ sep p q < 2*grid l)

lemma shell_meas (l) (hp : Measurable P) (hq : Measurable Q) :
    MeasurableSet {z | shellAt l (P z) (Q z)} :=
  (measurableSet_le measurable_const (msep hp hq)).inter
    ((MeasurableSet.const _).union (measurableSet_lt (msep hp hq) measurable_const))

lemma shell_small (hp : eligible a j p) (hq : eligible a j q)
    (ht : p.1 < q.1) (h : shellAt l p q) : sep p q < 2*grid l := by
  rcases h.2 with rfl|hh
  · have hx : sep p q ≤ 1 := by
      rw [sep_le zero_le_one]
      constructor
      · rw [abs_of_pos (sub_pos.mpr ht)]
        linarith only [(box_time hp.1).1,(box_time hq.1).2]
      exact (abs_sub ..).trans ((add_le_add (box_space hq.1) (box_space hp.1)).trans
        (by norm_num))
    rw [Mix.grid_zero]
    linarith only [hx]
  exact hh

lemma shell_cover (ht : p.1 < q.1) : ∃ l, shellAt l p q := by
  by_cases h : 1 ≤ sep p q
  · exact ⟨0,by rw [Mix.grid_zero];exact h,Or.inl rfl⟩
  have he : ∃ i, grid i ≤ sep p q :=
    ((Mix.grid_lim.eventually (gt_mem_nhds (sep_pos ht))).exists.imp fun _ hh => le_of_lt hh)
  let i := Nat.find he
  refine ⟨i,Nat.find_spec he,?_⟩
  by_cases hi : i = 0
  · exact Or.inl hi
  right
  have hh := Nat.find_min he (show i-1 < i by omega)
  have eq : grid (i-1) = 2*grid i := by
    have ee := Mix.grid_succ (i-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at ee
    linarith only [ee]
  exact (lt_of_not_ge hh).trans_eq eq

lemma shell_unique (h₁ : shellAt i p q) (h₂ : shellAt k p q) : i = k := by
  have le {m n} (hm : shellAt m p q) (hn : shellAt n p q) : n ≤ m := by
    by_contra! he
    have hj := grid_anti (show m+1 ≤ n from he)
    rw [Mix.grid_succ] at hj
    have hu := hn.2.resolve_left (by omega)
    linarith only [hu,hj,hm.1]
  exact Nat.le_antisymm (le h₂ h₁) (le h₁ h₂)

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.shell_meas
#print axioms StableHeat.Cut.Ranked.shell_small
#print axioms StableHeat.Cut.Ranked.shell_cover
#print axioms StableHeat.Cut.Ranked.shell_unique

