import checks.DriftOnStrip

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

/-- The integrated identity at fixed heat time, for every offset
ε ≥ 0. The two terms on the right are separately integrable. -/
theorem static_balance (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hh : h ∈ Ioo (0:ℝ) 1) (he : 0 ≤ ε) :
    let D₀ := fun z => deriv (shiftScore q ε T P X Y z) h
    let J₀ := fun z => shiftPrice q ε T P a u v z h
    IntegrableOn D₀ (Ioc s t) ∧ IntegrableOn J₀ (Ioc s t) ∧
    shiftScore q ε T P X Y t h - shiftScore q ε T P X Y s h =
      (∫ z in Ioc s t, D₀ z) + ∫ z in Ioc s t, J₀ z := by
  have hd := slope_on_strip q hx hy hs ht hh he
  have hj := income_on_strip q hx hy ha hs hst ht hh he
  have hD : (fun z => ∫ x, stripSlope q ε T P X Y h (x,z) ∂spatialWeight)
      =ᵐ[volume.restrict (Ioc s t)] fun z => deriv (shiftScore q ε T P X Y z) h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact (shiftScore_deriv q hx hy ⟨hs.trans hz.1.le,hz.2.trans ht⟩ hh he).deriv.symm
  have hJ (z) : shiftPrice q ε T P a u v z h =
      ∫ x, stripIncome q ε T P a u v h (x,z) ∂spatialWeight := rfl
  refine ⟨hd.integral_prod_right.congr hD,hj.integral_prod_right,?_⟩
  dsimp only
  simp_rw [hJ]
  rw [← integral_congr_ae hD,← integral_prod_symm _ hd,← integral_prod_symm _ hj,
    integral_prod _ hd,integral_prod _ hj,← integral_add hd.integral_prod_left hj.integral_prod_left,
    shiftScore,shiftScore,← integral_sub
      (pay_int q hx hy ⟨hs.trans hst,ht⟩ ⟨hh.1,hh.2.le⟩ he)
      (pay_int q hx hy ⟨hs,hst.trans ht⟩ ⟨hh.1,hh.2.le⟩ he)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    (stationary_weighted q hx hy ha hs hst ht hh x he).2.2)

lemma static_subinterval (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hh : h ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun z => deriv (score q T P X Y z) h) (Ioc s t) ∧
    IntegrableOn (fun z => priced q T P a u v z h) (Ioc s t) ∧
    score q T P X Y t h - score q T P X Y s h =
      (∫ z in Ioc s t, deriv (score q T P X Y z) h) + ∫ z in Ioc s t, priced q T P a u v z h := by
  simpa only [shiftScore_zero,shiftPrice_zero] using
    static_balance q hx hy ha hs hst ht hh (le_refl 0)

end StableHeat.Physical

#print axioms StableHeat.Physical.static_balance
#print axioms StableHeat.Physical.static_subinterval

