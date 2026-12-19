import StableHeat.Pointwise.Score

/-! Lemma 2.13. Classical heat-time derivatives at every h in the open interval (0,1). -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}


lemma derivative_at {D G J : ℝ → ℝ} (b : Balance.Increment D G J)
    (hh : h ∈ Ioo (0:ℝ) 1) (hc : ContinuousAt J h) (hd : ContinuousAt G h) :
    HasDerivAt D (J h-G h) h := by
  have hv : Ioc (0:ℝ) 1 ∈ 𝓝 h := Ioc_mem_nhds hh.1 hh.2
  have he : Ioc (0:ℝ) h ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right hh.2.le
  have h₁ := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh.1.le).mpr (b.full.mono_set he))
    ⟨_,hv,b.full.aestronglyMeasurable⟩ hc
  have h₂ := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh.1.le).mpr (b.input.mono_set he))
    ⟨_,hv,b.input.aestronglyMeasurable⟩ hd
  refine (h₁.sub h₂).congr_of_eventuallyEq ?_
  filter_upwards [hv] with r hr
  rw [Pi.sub_apply,intervalIntegral.integral_of_le hr.1.le,intervalIntegral.integral_of_le hr.1.le]
  exact eq_sub_of_add_eq (b.primitive hr)

theorem physical_pointwise (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) :
    Tendsto (deficit q τ T P X Y u v) (𝓝[>] 0) (𝓝 0) ∧
    (∀ h ∈ Ioc (0:ℝ) 1, 0 ≤ deficit q τ T P X Y u v h) ∧
    IntegrableOn (flux q τ T P a u v) (Ioc 0 1) ∧
    ∀ h ∈ Ioo (0:ℝ) 1,
      HasDerivAt (deficit q τ T P X Y u v) (flux q τ T P a u v h - deltaF q τ T P X Y h) h ∧
      score q T P X Y T h - score q T P X Y τ h =
        -deriv (deficit q τ T P X Y u v) h + flux q τ T P a u v h := by
  have b := increments q hx hy ha hτ ht
  refine ⟨b.limit,b.pos,b.full,fun h hh => ?_⟩
  have he := derivative_at b hh (flux_time q hx hy ha hτ T hh)
    ((score_time_continuous q hx hy ⟨hτ.trans ht,le_rfl⟩ hh).sub
      (score_time_continuous q hx hy ⟨hτ,ht⟩ hh))
  refine ⟨he,?_⟩
  rw [he.deriv,deltaF]
  ring

end StableHeat.Physical

