import checks.EventCode

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
/-! Measurable projection for an arbitrary first space and a standard
Borel second space, including the debut of a product-measurable set. -/
open MeasurableSpace
variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
variable {P : Measure I} [SFinite P]

theorem projection [StandardBorelSpace J] {S : Set (I × J)} (hS : MeasurableSet S) :
    NullMeasurableSet {w | ∃ t, (w,t) ∈ S} P := by
  obtain ⟨q,hq,T,hT,he⟩ := coded hS
  have hh : AnalyticSet (Prod.fst '' T) := hT.analyticSet_image measurable_fst
  have heq : {w | ∃ t, (w,t) ∈ S} = q ⁻¹' (Prod.fst '' T) := by
    ext w
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨(q w,t),(he w t).mp ht,rfl⟩
    rintro ⟨⟨v,t⟩,hv,he'⟩
    exact ⟨t,(he w t).mpr (by rw [← show v = q w from he']; exact hv)⟩
  rw [heq]
  exact analytic_pullback hh hq

theorem debut {S : Set (I × ℝ)} {F : I → ℝ} (hS : MeasurableSet S)
    (hF : ∀ᵐ w ∂P, ∀ r : ℝ, F w < r ↔ ∃ t < r, (w,t) ∈ S) :
    AEMeasurable F P := by
  apply NullMeasurable.aemeasurable
  refine nullMeasurable_of_Iio fun r => ?_
  have h := projection (P := P) ((measurableSet_lt measurable_snd
    (measurable_const (a := r))).inter hS)
  exact h.congr (hF.mono fun w hw => (hw r).symm)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.projection
#print axioms StableHeat.Growth.Sampling.debut

