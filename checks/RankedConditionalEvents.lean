import checks.RankedOptionalChain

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

lemma unit_meas (hm : MeasurableSet E) : Measurable (unitEvent E) :=
  measurable_const.indicator hm

lemma unit_int (a) (hm : MeasurableSet E) : Integrable (unitEvent E) (sample a) :=
  (integrable_const (1:ℝ)).indicator hm

lemma unit_nn (a E) : 0 ≤ᵐ[sample a] unitEvent E := by
  apply ae_of_all
  intro o
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma unit_mean (a) (hm : MeasurableSet E) :
    (∫ o, unitEvent E o ∂sample a) = (sample a).real E := by
  rw [unitEvent,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

lemma unit_inter (E A : Set Outcome) :
    unitEvent (E ∩ A) = E.indicator (unitEvent A) := by
  funext o
  by_cases h : o ∈ E <;> by_cases h' : o ∈ A <;> simp [unitEvent,h,h']

/-- A conditional bound obtained on a past event is a bound for the original
success indicators on that event. -/
theorem condition_success (h : LiftBound a j k (unitEvent (E ∩ A)) Y C)
    (hc : 0 ≤ C) (hm : MeasurableSet E) (hn : MeasurableSet A)
    (he : MeasurableSet[information a j k] (forget (sample a) ⁻¹' E))
    (hy : Measurable Y) (hp : 0 ≤ᵐ[sample a] Y) (hj : Integrable Y (sample a)) :
    ∀ᵐ o ∂law a, forget (sample a) o ∈ E →
      (law a)[liftValue a (unitEvent A) | information a j k] o ≤
        C * (law a)[liftValue a Y | information a j k] o := by
  have hb := h.conditional hc (unit_meas (hm.inter hn)) hy (unit_nn ..) hp hj
  rw [unit_inter] at hb
  filter_upwards [hb,conditional_on_event (unit_int a hn) he] with o ho hd ho'
  change (law a)[_ | _] o ≤ _ at ho
  rw [hd,indicator_of_mem (mem_preimage.mpr ho')] at ho
  exact ho

lemma LiftBound.mean (h : LiftBound a j k (unitEvent E) Y C) (hc : 0 ≤ C)
    (hm : MeasurableSet E) (hp : 0 ≤ᵐ[sample a] Y) (hi : Integrable Y (sample a)) :
    (sample a).real E ≤ C * ∫ o, Y o ∂sample a := by
  have he := h.real_le hc (unit_nn ..) hp (unit_int a hm) hi (full_trace a j k)
  rwa [Measure.restrict_univ,unit_mean a hm] at he

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.unit_int
#print axioms StableHeat.Cut.Ranked.unit_mean
#print axioms StableHeat.Cut.Ranked.condition_success
#print axioms StableHeat.Cut.Ranked.LiftBound.mean

