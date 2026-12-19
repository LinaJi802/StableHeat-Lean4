import StableHeat.Bands.Budget
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integration of a weak-Lᵅ tail. The case of zero input cost
is included so no positivity of the integrand is needed. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {C B : ℝ}

lemma power_tail (ha : 1 < a) (hc : 0 ≤ C) (hr : 0 < r) :
    (∫⁻ v in Ioi r, ENNReal.ofReal (C*v^(-a))) = ENNReal.ofReal (C*r^(1-a)/(a-1)) := by
  have he : -a < -1 := neg_lt_neg ha
  have hi := (integrableOn_Ioi_rpow_of_lt he hr).const_mul C
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi r)] fun v => C*v^(-a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg hc (rpow_nonneg (hr.trans hv).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,integral_Ioi_rpow_of_lt he hr,
    show -a+1 = -(a-1) by ring,neg_div_neg_eq,show -(a-1) = 1-a by ring,mul_div_assoc]

lemma layer_bound (ha : 1 < a) (hc : 0 ≤ C) (hr : 0 < r)
    (h : ∀ v > 0, P {w | v < X w} ≤ ENNReal.ofReal (C*v^(-a))) :
    (∫⁻ v in Ioi (0:ℝ), P {w | v < X w}) ≤ ENNReal.ofReal (r + C*r^(1-a)/(a-1)) := by
  have hd : Disjoint (Ioc 0 r) (Ioi r) := disjoint_left.mpr fun _ hx hy => (lt_of_lt_of_le hy hx.2).false
  have hp := sub_pos.mpr ha
  rw [← Ioc_union_Ioi_eq_Ioi hr.le,lintegral_union measurableSet_Ioi hd,
    ENNReal.ofReal_add hr.le (by positivity),← power_tail ha hc hr]
  apply add_le_add
  · refine (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) (fun v =>
      (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := P)))).trans_eq ?_
    rw [setLIntegral_one,Real.volume_Ioc,sub_zero]
  exact setLIntegral_mono' measurableSet_Ioi (fun v hv => h v (hr.trans hv))

lemma tail_mean (ha : 1 < a) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hm : Measurable X) (hn : ∀ w, 0 ≤ X w) (h : ∀ v > 0,
      P.real {w | v < X w} ≤ C*v^(-a)*B) :
    Budget P X ((1+C/(a-1))*B^(1/a)) := by
  have hp := sub_pos.mpr ha
  have h' (v) (hv : 0 < v) : P {w | v < X w} ≤ ENNReal.ofReal (C*B*v^(-a)) := by
    rw [mul_right_comm C B]
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (h v hv)
  refine Budget.of_cap hm (ae_of_all _ hn) (by positivity) ?_
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ hn) hm.aemeasurable]
  rcases hb.eq_or_lt with rfl|hb
  · refine (setLIntegral_mono' measurableSet_Ioi h').trans ?_
    simp
  let r := B^(1/a)
  have hr : 0 < r := by unfold r; positivity
  have he : r^a = B := by
    unfold r
    rw [one_div,rpow_inv_rpow hb.le (zero_lt_one.trans ha).ne']
  refine (layer_bound ha (mul_nonneg hc hb.le) hr h').trans_eq ?_
  rw [rpow_sub hr,rpow_one,he]
  change ENNReal.ofReal (r+C*B*(r/B)/(a-1)) = ENNReal.ofReal ((1+C/(a-1))*r)
  congr 1
  field_simp

end StableHeat.Poisson
