import checks.StationaryIdentity

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

lemma from_intervals (hst : s ≤ t) (hi : IntegrableOn g (Ioc s t))
    (he : ∀ r ∈ Icc s t, f r-f s = ∫ z in Ioc s r, g z) :
    AbsolutelyContinuousOnInterval f s t ∧
    ∀ᵐ r ∂volume.restrict (Ioc s t), HasDerivAt f (g r) r := by
  have hu := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hi
  constructor
  · have hc : ContDiffOn ℝ 1 (fun _ : ℝ => f s) (uIcc s t) := contDiffOn_const
    refine ((hu.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add
      hc.absolutelyContinuousOnInterval).congr ?_
    intro r hr
    rw [uIcc_of_le hst] at hr
    simp only [Pi.add_apply,intervalIntegral.integral_of_le hr.1]
    exact (sub_eq_iff_eq_add.mp (he r hr)).symm
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hu.ae_hasDerivAt_integral]
    with r hr hv
  have hd := hv (mem_uIcc_of_le hr.1.le hr.2.le) s (left_mem_uIcc (a := s) (b := t))
  refine (hd.add_const (f s)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
  rw [intervalIntegral.integral_of_le hz.1.le]
  exact sub_eq_iff_eq_add.mp (he z (Ioo_subset_Icc_self hz))

lemma weighted_primitive {p : ℝ → ℝ} (hst : s ≤ t)
    (hp : AbsolutelyContinuousOnInterval p s t) (hi : IntegrableOn g (Ioc s t))
    (he : ∀ r ∈ Icc s t, f r-f s = ∫ z in Ioc s r, g z) :
    IntegrableOn (fun z => deriv p z*f z+p z*g z) (Ioc s t) ∧
    p t*f t-p s*f s = ∫ z in Ioc s t, deriv p z*f z+p z*g z := by
  obtain ⟨hf,hd⟩ := from_intervals hst hi he
  have h₁ := hp.intervalIntegrable_deriv.mul_continuousOn hf.continuousOn
  have h₂ := hf.intervalIntegrable_deriv.continuousOn_mul hp.continuousOn
  have ha : (fun z => deriv p z*f z+p z*deriv f z) =ᵐ[volume.restrict (Ioc s t)]
      fun z => deriv p z*f z+p z*g z := hd.mono fun z hz => by dsimp only; rw [hz.deriv]
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp (h₁.add h₂)).congr ha,?_⟩
  rw [← integral_congr_ae ha,← intervalIntegral.integral_of_le hst,
    hp.integral_deriv_mul_eq_sub hf]

end StableHeat.Physical

#print axioms StableHeat.Physical.from_intervals
#print axioms StableHeat.Physical.weighted_primitive

