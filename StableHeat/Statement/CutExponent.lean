import StableHeat.Statement.CutIntensity

/-! Direct integral form of the Laplace exponent used in Section 3. -/
noncomputable section
namespace StableHeat.Statement
open MeasureTheory Real Set Poisson
open scoped ENNReal
variable {a d v : ℝ}

theorem cutoff_rate (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    cutMeasure a d univ = ENNReal.ofReal (cAlpha a * d^(-a)/a) := by
  have h := cut_image (zero_lt_one.trans ha.1) hd (x := 1) zero_le_one
    (f := (Ioi (0:ℝ)).indicator (fun _ => (1:ℝ≥0∞)))
    (measurable_const.indicator measurableSet_Ioi) (indicator_of_notMem (by simp) _)
  have hm : ∀ᵐ r ∂cutMeasure a d, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [ENNReal.ofReal_one,one_mul,lintegral_congr_ae (f := (Ioi (0:ℝ)).indicator
    (fun _ => (1:ℝ≥0∞))) (g := fun _ => 1) (hm.mono fun _ hr =>
      indicator_of_mem (show _ ∈ Ioi (0:ℝ) from hr) _),lintegral_one] at h
  change _ = ENNReal.ofReal (Cut.count a d)
  rw [← h,← mul_one (Cut.count a d),← Cut.effective ha hd (x := 1) zero_le_one,
    ← lintegral_indicator_one (show MeasurableSet {z | 0 < Cut.J a d 1 z} from
      measurableSet_lt measurable_const (by unfold Cut.J SPDE.Dynkin.root; fun_prop))]
  rfl

theorem cut_measure_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    (∫⁻ r, ENNReal.ofReal r ∂cutMeasure a d) =
      ENNReal.ofReal (cAlpha a * d^(1-a)/(a*(a-1))) := by
  have h := cut_image (zero_lt_one.trans ha.1) hd (x := 1) zero_le_one
    ENNReal.measurable_ofReal ENNReal.ofReal_zero
  rw [ENNReal.ofReal_one,one_mul] at h
  exact h.symm.trans (by simpa only [mul_one,Cut.kill] using! Cut.mean ha hd (x := 1) zero_le_one)

def cutExponent (a d v : ℝ) :=
  cAlpha a * ∫ r in Ioi (0:ℝ), (exp (-(v*r))-1+v*r)*(r+d)^(-1-a)

theorem cutExponent_eq (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (v : ℝ) :
    cutExponent a d v = Cut.ψ a d v := by
  have hm : cutExponent a d v = ∫ r, κ (v*r) ∂cutMeasure a d := by
    rw [cutMeasure,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),cutExponent,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (Levy.c_pos ha).le
      (rpow_nonneg (add_pos (show 0 < r from hr) hd).le _)),smul_eq_mul,κ]
    ring
  have h := cut_image (zero_lt_one.trans ha.1) hd (x := 1) zero_le_one
    (f := fun r => ENNReal.ofReal (κ (v*r))) (by unfold κ; fun_prop) (by simp)
  simp only [ENNReal.ofReal_one,one_mul,one_rpow] at h
  rw [hm,Cut.ψ,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => κ_nn _)
    (by unfold κ; fun_prop),integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => κ_nn _)
    (by unfold κ; fun_prop)]
  exact congrArg ENNReal.toReal h.symm

theorem cutoff_branch (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) {x : ℝ}
    (hx : 0 ≤ x) (hv : 0 ≤ v) :
    (∫ z, κ (v*max (x ^ (1/a)*z-d) 0) ∂nu a) = x*cutExponent a d v ∧
    0 ≤ v^a-cutExponent a d v ∧
    v^a-cutExponent a d v ≤ v^2*(cAlpha a * d^(2-a)*(1/(2-a)+1/(a-1))) := by
  rw [cutExponent_eq ha hd]
  exact Cut.branch ha hd hx hv

end StableHeat.Statement

