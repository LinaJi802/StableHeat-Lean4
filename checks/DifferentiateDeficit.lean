import checks.ClosedHeatContinuity

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

lemma deficit_integrals (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hτ : 0 ≤ τ) (hh : h ∈ Ioc (0:ℝ) 1) (T) :
    deficit q τ T P X Y u v h =
      (∫ z in Ioc τ T, score₀ q T P u v z) -
        ∫ z in Ioc τ T, score q T P X Y z h :=
  integral_sub (score₀_time q hx hy hτ T) (score_time q hx hy hτ hh T)

lemma deficit_on_closed (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hτ : 0 ≤ τ) (hh : 0 < h) (T) :
    ContinuousOn (deficit q τ T P X Y u v) (Icc h 1) := by
  have hc : ContinuousOn (fun r => ∫ s in Ioc τ T, score q T P X Y s r) (Icc h 1) := by
    refine continuousOn_of_dominated (F := fun r s => score q T P X Y s r)
      (fun r hr => (score_time q hx hy hτ ⟨hh.trans_le hr.1,hr.2⟩ T).aestronglyMeasurable)
      ?_ (integrable_const (2*mass μ)) ?_
    · intro r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs,abs_of_nonneg (score_nn q _ _ _ _ _ _)]
      exact (score_budget q T hx hy (hτ.trans hs.1.le) (hh.trans_le hr.1)).le
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact score_on_closed q hx hy ⟨hτ.trans hs.1.le,hs.2⟩ hh
  exact (continuousOn_const.sub hc).congr fun r hr =>
    deficit_integrals q hx hy hτ ⟨hh.trans_le hr.1,hr.2⟩ T

/-- The negative derivative is the integral in physical time of the partial
heat derivative. This fixes the sign in (2.36). -/
lemma deficit_partial (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hτ : 0 ≤ τ) (T) (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deficit q τ T P X Y u v)
      (-(∫ z in Ioc τ T, deriv (score q T P X Y z) h)) h := by
  have hd := (Manuscript.Details.score_integral_deriv q hx hy hτ (le_refl T) hh).2
  refine (hd.const_sub (∫ z in Ioc τ T, score₀ q T P u v z)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hh.1 hh.2] with r hr
  exact deficit_integrals q hx hy hτ ⟨hr.1,hr.2.le⟩ T

end StableHeat.Physical

#print axioms StableHeat.Physical.deficit_integrals
#print axioms StableHeat.Physical.deficit_on_closed
#print axioms StableHeat.Physical.deficit_partial

