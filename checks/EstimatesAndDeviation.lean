import checks.EstimatesAtOneCutoff
import checks.RankDeviationProbability
import checks.SimultaneousCutoffs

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


lemma RowEstimates.lower {Z : World → ℝ} (hs : RowEstimates a d μ B K C H U)
    (hr : 2*radius a U.j ≤ r) (hf : Concentration.known r Z) (hm : Measurable Z)
    (hc : 0 < C) :
    (lowRate H*C)^2/(4*secondBound a B K H U.H) ≤
      (base a).real (deviation a μ d H Z) := by
  obtain ⟨hl,hu,hv⟩ := hs.departure hr hf hm
  exact square_lower (secondBound_pos _ _ hs.parameters.hK ..) measureReal_nonneg
    (mul_pos (lowRate_pos H) hc).le (hl.trans (hu.trans hv))

theorem estimates_at_scale {G : Mix.Bounds}
    (hs : fineRow a μ B K C H G j d) (hj : 2 ≤ j) :
    d ∈ Ioc (0:ℝ) ((grid j)^(StableHeat.p a)/(j:ℝ)) ∧
      ∃ U : Rule, U.j = j ∧ U.H = G ∧ RowEstimates a d μ B K C H U := by
  obtain ⟨hd,U,hU,hG,h,hv⟩ := hs
  exact ⟨hd,U,hU,hG,estimates_for_one_row h (by rwa [hU]) hv⟩

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.RowEstimates.lower
#print axioms StableHeat.Cut.Ranked.estimates_at_scale

