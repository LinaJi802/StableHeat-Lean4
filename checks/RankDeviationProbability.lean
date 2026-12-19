import checks.DeviationChain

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

lemma square_lower {M R : ℝ} (hr : 0 < R) (hp : 0 ≤ m) (hb : 0 ≤ M)
    (he : M ≤ 2 * √R * √m) : M^2/(4*R) ≤ m := by
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ hb he 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt hp]
  ring

variable (hs : Setup a d μ B K H U)
include hs

theorem deviation_probability {Z : World → ℝ} (hj : 2 ≤ U.j) (hr : 2*radius a U.j ≤ r)
    (hf : Concentration.known r Z) (hm : Measurable Z)
    (hc : 0 < C) (he : C ≤ ∫ v, value U a d μ B K v ∂sample a) :
    (lowRate H*C)^2/(4*secondBound a B K H U.H) ≤
      (base a).real (deviation a μ d H Z) := by
  obtain ⟨hl,hu,hv⟩ := deviation_chain hs hj hr hf hm he
  exact square_lower (secondBound_pos _ _ hs.hK ..) measureReal_nonneg
    (mul_pos (lowRate_pos H) hc).le (hl.trans (hu.trans hv))

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.square_lower
#print axioms StableHeat.Cut.Ranked.deviation_probability

