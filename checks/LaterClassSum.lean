import checks.ClassProbabilitySum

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

lemma later_support (h : Candidates a U.j o.1 S) (d μ B K i l) :
    Function.support (fun k => rowWeight U a d μ B K i l k o) ⊆ Ioi i := by
  intro k hk
  refine later (I := inClass U a d μ B K l) h ?_
  exact of_not_not fun he => hk (indicator_of_notMem he _)

variable (hs : Setup a d μ B K H U)
include hs

lemma probability_support (i l) :
    Function.support (fun k => (sample a).real (jointClass U a d μ B K H i k l)) ⊆ Ioi i := by
  intro k hk
  by_contra hn
  have he : ∀ᵐ o ∂sample a, o ∉ jointClass U a d μ B K H i k l := by
    filter_upwards [good_list hs.ha U.j] with o ho hv
    exact hn (later ho.choose_spec hv.1)
  have hz : sample a (jointClass U a d μ B K H i k l) = 0 := by simpa using ae_iff.mp he
  exact hk (by simp [measureReal_def,hz])

/-- The sum over later ranks in the text, with both intermediate factors
and an explicit packing constant. -/
theorem later_sum (i l : ℕ) :
    let p := fun k => (sample a).real (jointClass U a d μ B K H i k l)
    let M := finished U a d μ B K i
    let T := ∫ o, M o * ∑' k : Ioi i, rowWeight U a d μ B K i l k o ∂sample a
    let D := pairRate H a (relax U.H) * (grid l)^(-H.power)
    Summable (fun k : Ioi i => p k) ∧
    (∑' k : Ioi i, p k) ≤ D * T ∧
    D * T ≤ rowConstant a B K H U.H * (grid l)^(B-H.power) * ∫ o, M o ∂sample a := by
  have he : (∫ o, finished U a d μ B K i o * ∑' k : Ioi i,
      rowWeight U a d μ B K i l k o ∂sample a) =
      ∫ o, finished U a d μ B K i o * rowTotal U a d μ B K i l o ∂sample a := by
    refine integral_congr_ae ?_
    filter_upwards [good_list hs.ha U.j] with o ho
    exact congrArg (_ * ·) (tsum_subtype_eq_of_support_subset
      (later_support ho.choose_spec d μ B K i l))
  dsimp only
  rw [tsum_subtype_eq_of_support_subset (probability_support hs i l),he]
  have hb := sum_one_row hs i l
  exact ⟨hb.1.subtype _,hb.2⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.later_support
#print axioms StableHeat.Cut.Ranked.probability_support
#print axioms StableHeat.Cut.Ranked.later_sum

