import checks.SingleMarkChange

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


def compared (a d : ℝ) (μ : State) (j i : ℕ) (o : Outcome) :=
  branches a d μ j o.1 (slot a j i o)

lemma unchanged_at_rank (ha : a ∈ Ioo (1:ℝ) 2) (U : Rule) (d μ B K i) :
    ∀ᵐ o ∂sample a, let o' := Randomized.T a U.j i o
      Randomized.T a U.j i o' = o ∧
      (o' ∈ singleAccepted U a d μ B K i ↔ o ∈ singleAccepted U a d μ B K i) ∧
      (slot a U.j i o').1 = (slot a U.j i o).1 ∧
      (slot a U.j i o').2.1 = (slot a U.j i o).2.1 ∧
      compared a d μ U.j i o' = compared a d μ U.j i o ∧
      N o'.1 + Measure.dirac (slot a U.j i o) = N o.1 + Measure.dirac (slot a U.j i o') := by
  have ha' := zero_lt_one.trans ha.1
  filter_upwards [good_list ha U.j,
    Measure.quasiMeasurePreserving_fst.ae (candidates_restore a U.j),
    (T_by_conditioning ha U.j i).quasiMeasurePreserving.ae (good_list ha U.j)] with o h₁ hr h₂
  obtain ⟨S,h⟩ := h₁
  obtain ⟨V,hv⟩ := h₂
  let o' := Randomized.T a U.j i o
  by_cases ho : occurs a U.j i o.1
  · obtain ⟨p,hp,hi⟩ := (h.occurs_iff i).mp ho
    have he := hr S h p hp
    have hh := h.hit hp
    obtain ⟨ht,hu,hk⟩ := exact_change ha' h hp hi he hv
    have ht' : o'.1 = replaceOne a U.j o.1 p := h.turn_eq hp hi
    have hk' : slot a U.j i o' = mate a U.j p := hk
    have hw : slot a U.j i o = p := h.pick_eq hp hi
    refine ⟨Prod.ext ht rfl,?_,?_,?_,?_,?_⟩
    · change o' ∈ singleAccepted U a d μ B K i ↔ _
      simp only [singleAccepted,mem_ofPred_eq,hk',hw]
      refine and_congr (iff_of_true hu ho) ?_
      rw [ht']
      exact accepted_replace ha' hh he d μ B K o.2
    · rw [hk',hw]; rfl
    · rw [hk',hw]; rfl
    · rw [compared,compared,hk',hw,ht']
      exact same_branches ha' hh he d μ
    · rw [hk',hw,ht']
      exact one_point_changed he U.j
  have he : Randomized.T a U.j i o = o := Prod.ext
    (show turn a U.j i o.1 = o.1 by rw [turn,ite_eq_right ho]) rfl
  simp only [he,iff_self,and_self]

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.unchanged_at_rank

