import checks.RankMomentComparison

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

lemma lift_integrable (hi : Integrable X (sample a)) : Integrable (liftValue a X) (law a) :=
  (completion_preserves (sample a)).integrable_comp_of_integrable hi

lemma lift_meas (a) (hm : Measurable X) : Measurable (liftValue a X) :=
  hm.comp (mforget _)

lemma lift_integral (hm : Measurable X) (hA : MeasurableSet A)
    (he : D =ᵐ[law a] forget (sample a) ⁻¹' A) :
    (∫ o in D, liftValue a X o ∂law a) = ∫ o in A, X o ∂sample a :=
  (setIntegral_congr_set he).trans (completion_integral _ hm hA)

lemma info_le_ae (hm : Measurable[information a j k] X')
    (hn : Measurable[information a j k] Y')
    (hi : Integrable X' (law a)) (hj : Integrable Y' (law a))
    (he : ∀ D, MeasurableSet[information a j k] D →
      (∫ o in D, X' o ∂law a) ≤ ∫ o in D, Y' o ∂law a) :
    X' ≤ᵐ[law a] Y' := by
  have hc := information_le a j k
  refine ae_of_ae_trim hc (ae_le_of_forall_setIntegral_le
    (hi.trim hc hm.stronglyMeasurable) (hj.trim hc hn.stronglyMeasurable) ?_)
  intro D hD _
  rw [← setIntegral_trim hc hm.stronglyMeasurable hD,← setIntegral_trim hc hn.stronglyMeasurable hD]
  exact he D hD

theorem LiftBound.conditional (h : LiftBound a j k X Y C) (hc : 0 ≤ C)
    (hm : Measurable X) (hn : Measurable Y)
    (hx : 0 ≤ᵐ[sample a] X) (hy : 0 ≤ᵐ[sample a] Y) (hj : Integrable Y (sample a)) :
    (law a)[liftValue a X | information a j k] ≤ᵐ[law a]
      fun o => C * (law a)[liftValue a Y | information a j k] o := by
  have hi := h.integrable hm hx hj
  refine info_le_ae (j := j) (k := k) stronglyMeasurable_condExp.measurable
    (measurable_const.mul stronglyMeasurable_condExp.measurable)
    integrable_condExp (integrable_condExp.const_mul C) ?_
  intro D hD
  obtain ⟨A,hA,he⟩ := trace_exists hD
  rw [setIntegral_condExp (information_le a j k) (lift_integrable hi) hD,
    integral_const_mul,setIntegral_condExp (information_le a j k) (lift_integrable hj) hD,
    lift_integral hm hA.meas he,lift_integral hn hA.meas he]
  exact h.real_le hc hx hy hi hj hA

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.lift_integrable
#print axioms StableHeat.Cut.Ranked.lift_integral
#print axioms StableHeat.Cut.Ranked.info_le_ae
#print axioms StableHeat.Cut.Ranked.LiftBound.conditional

