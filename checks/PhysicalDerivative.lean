import checks.DifferentiatedBalance

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

lemma subinterval_drift (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hs : s ∈ Icc τ T)
    (hh : h ∈ Ioo (0:ℝ) 1) :
    score q T P X Y s h - score q T P X Y τ h =
      ∫ r in Ioc τ s, deriv (score q T P X Y r) h + priced q T P a u v r h := by
  have hf := score_integral_deriv q hx hy hτ hs.2 hh
  have hr := accumulated_control q hx hy ha hτ hs.2 hh
  rw [integral_add hf.1 hr.1]
  exact differentiated_balance (setup_hessian q T hx hy ha) hτ hs.1 hh
    (score_time_continuous q hx hy ⟨hτ.trans hs.1,hs.2⟩ hh)
    (score_time_continuous q hx hy ⟨hτ,hs.1.trans hs.2⟩ hh) hr.2 hf.2

theorem physical_derivative (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T)
    (hh : h ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ s ∂volume.restrict (Ioc τ T),
      DifferentiableAt ℝ (score q T P X Y s) h ∧
      HasDerivAt (fun r => score q T P X Y r h)
        (deriv (score q T P X Y s) h + priced q T P a u v s h) s := by
  have hf := (score_integral_deriv q hx hy hτ (le_refl T) hh).1
  have hr := (accumulated_control q hx hy ha hτ (le_refl T) hh).1
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (show IntegrableOn (fun r => deriv (score q T P X Y r) h + priced q T P a u v r h)
      (Ioc τ T) from hf.add hr)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hi.ae_hasDerivAt_integral]
    with r hu hv
  refine ⟨(score_derivative q hx hy ⟨hτ.trans hu.1.le,hu.2.le⟩ hh
    ⟨half_lt_self hh.1,hh.2⟩).1,?_⟩
  have hd := hv (mem_uIcc_of_le hu.1.le hu.2.le) τ (left_mem_uIcc (a := τ) (b := T))
  refine (hd.add_const (score q T P X Y τ h)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
  rw [intervalIntegral.integral_of_le hz.1.le]
  exact sub_eq_iff_eq_add.mp (subinterval_drift q hx hy ha hτ (Ioo_subset_Icc_self hz) hh)

end Details

end Manuscript

#print axioms Manuscript.Details.subinterval_drift
#print axioms Manuscript.Details.physical_derivative

