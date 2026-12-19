import checks.ZoomMap

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)

lemma jump_size : D.jumpUnit^a = D.h * √D.h := by
  have h : 0 < a := zero_lt_one.trans D.ha.1
  rw [jumpUnit,← rpow_mul D.hh.le,sqrt_eq_rpow]
  conv_rhs => lhs; rw [← rpow_one D.h]
  rw [← rpow_add D.hh]
  congr 1
  field_simp
  ring

lemma jump_balance : D.h^(-p a)*D.jumpUnit = (D.h^(-γ a))^(1/a) := by
  have h : 0 < a := zero_lt_one.trans D.ha.1
  have h' := sub_pos.mpr D.ha.1
  rw [jumpUnit,← rpow_add D.hh,← rpow_mul D.hh.le]
  congr 1
  unfold γ p
  field_simp
  ring

lemma affine_volume (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (volume : Measure ℝ).map (fun y => x+c*y) = ENNReal.ofReal c⁻¹ • volume := by
  have hm : Measurable (fun y : ℝ => x+y) := by fun_prop
  have hn : Measurable (fun y : ℝ => c*y) := by fun_prop
  rw [← show (fun y : ℝ => x+y) ∘ (fun y => c*y) = (fun y => x+c*y) from rfl,← Measure.map_map hm hn,
    Real.map_volume_mul_left hc.ne',abs_of_pos (inv_pos.mpr hc),
    Measure.map_smul _ hm.aemeasurable,map_add_left_eq_self]

lemma clock_volume : (volume.restrict (Ioi (0:ℝ))).map D.clock =
    ENNReal.ofReal D.h⁻¹ • volume.restrict (Ioi D.S) := by
  have he : D.clock ⁻¹' Ioi D.S = Ioi 0 := Set.ext fun t => D.after_iff t
  have hm : (volume : Measure ℝ).map D.clock = ENNReal.ofReal D.h⁻¹ • volume :=
    affine_volume _ D.hh
  rw [←he,←Measure.restrict_map D.cclock.measurable measurableSet_Ioi,hm,Measure.restrict_smul]

lemma place_volume : (volume : Measure ℝ).map D.place = ENNReal.ofReal (√D.h)⁻¹ • volume :=
  affine_volume _ D.root_pos

lemma jump_nu : (nu a).map D.jump = ENNReal.ofReal (D.h * √D.h) • nu a := by
  refine (Measure.ext_iff_lintegral _).mpr fun f hf => ?_
  rw [lintegral_map hf D.cjump.measurable,lintegral_smul_measure,smul_eq_mul,
    Levy.dilate D.jump_pos a hf,←D.jump_size,←mul_assoc,
    ← ENNReal.ofReal_mul (rpow_nonneg D.jump_pos.le _),←rpow_add D.jump_pos,
    add_neg_cancel,rpow_zero,ENNReal.ofReal_one,one_mul]
  rfl

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.jump_size
#print axioms StableHeat.Restart.Zoom.jump_balance
#print axioms StableHeat.Restart.Zoom.clock_volume
#print axioms StableHeat.Restart.Zoom.place_volume
#print axioms StableHeat.Restart.Zoom.jump_nu

