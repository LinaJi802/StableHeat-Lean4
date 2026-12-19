import checks.AbsorbingTest
import StableHeat.Joint.Probe

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


/-- The terminal singularity has an explicitly integrable upper bound. -/
def peak (L T r : ℝ) := L * Form.Z * (T-r)^(-(1/2):ℝ)

lemma peak_integral (L : ℝ) (hT : 0 ≤ T) :
    IntegrableOn (peak L T) (Ioc 0 T) ∧
    (∫ r in Ioc 0 T, peak L T r) = 2 * L * Form.Z * √T := by
  have hi := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
    (r := (-(1/2):ℝ)) (by norm_num)).comp_sub_left T).symm
  rw [sub_zero,sub_self] at hi
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi).const_mul _,?_⟩
  unfold peak
  rw [integral_const_mul,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left (fun r : ℝ => r^(-(1/2):ℝ)) T,
    sub_self,sub_zero,intervalIntegral.integral_of_le hT,power_Ioc (by norm_num) hT,
    show (-(1/2):ℝ)+1=1/2 by norm_num,sqrt_eq_rpow]
  ring

theorem smooth_error (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hb : 0 < b) (x : ℝ) :
    transform (functionV a (fun y => L * heatTest b x y) T) μ -
      (∫ ω, exp (-(L * M b x (state a d μ T ω))) ∂base a) ∈
      Icc 0 (mixed a d * (2 * L * Form.Z * √T)) := by
  let f := fun y => L * heatTest b x y
  have hf : Data f := (heatTest_data hb x).scale hL
  have hc : Continuous f := continuous_const.mul (Joint.heat_cont _ _)
  have hv := moving ha hf hc T
  obtain ⟨C,hC⟩ := hf.bound
  have hn : ∀ t x, 0 ≤ backward a T f t x := fun t => (hf.sol ha (T-t)).nn
  have he : ∀ t x, |backward a T f t x| ≤ C := fun t => hf.estimate ha hC (T-t)
  have hu : ∀ r ∈ Ioo 0 T, ∀ y, backward a T f r y ≤ peak L T r := by
    intro r hr y
    have ht := sub_pos.mpr hr.2
    apply (le_abs_self _).trans
    apply (heatTest_est ha hL hb ht y x).trans_eq
    rw [peak,Real.rpow_neg ht.le,← sqrt_eq_rpow]
    ring
  have h := error ha hd μ hT hv ((field_function hf ha hc).turn T).meas hn he
    (peak_integral L hT).1 hu
  rw [(peak_integral L hT).2] at h
  simpa only [backward,SPDE.reverse,sub_zero,value,sub_self,functionV_zero,
    transform,f,eval_scale,M] using h

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.peak_integral
#print axioms StableHeat.Cut.Laplace.smooth_error

