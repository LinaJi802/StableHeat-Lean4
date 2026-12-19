import checks.ZoomGain
import checks.ExceptionalCount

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
open Growth
variable {b L R m₀ : ℝ} {A : Set Ω} {H : Twin N μ η X Y u v}

lemma difference_scale (ho : (η : Measure ℝ) ≤ μ) :
    ((D.state μ : Measure ℝ) - (D.state η : Measure ℝ)) =
      ENNReal.ofReal D.weight • (((μ : Measure ℝ) - (η : Measure ℝ)).map D.offset) := by
  have he : (D.state μ : Measure ℝ) =
      ENNReal.ofReal D.weight • (((μ : Measure ℝ) - (η : Measure ℝ)).map D.offset) +
        (D.state η : Measure ℝ) := by
    rw [D.state_raw,D.state_raw,←smul_add,←Measure.map_add _ _ D.coffset.measurable,
      Measure.sub_add_cancel_of_le ho]
  rw [he,Measure.add_sub_cancel]

lemma background (η : State) :
    eval (D.state η) (Growth.window (1/32) 1 0) =
      D.weight * eval η (Growth.window (1/32) D.h D.ξ) := by
  rw [D.eval_state _ (window_data (by norm_num) _ _).meas]
  simp only [comp_def,Growth.window,sub_zero,sqrt_one,div_one,offset]
  rfl

lemma square (ho : (η : Measure ℝ) ≤ μ) :
    (∫⁻ y, ENNReal.ofReal (y^2) ∂((D.state μ : Measure ℝ) - (D.state η : Measure ℝ))) =
      ENNReal.ofReal D.weight *
        (ENNReal.ofReal D.h⁻¹ * ∫⁻ y, sqMark D.ξ y ∂((μ : Measure ℝ) - (η : Measure ℝ))) := by
  rw [D.difference_scale ho,lintegral_smul_measure,smul_eq_mul,
    lintegral_map (show Measurable fun y : ℝ => ENNReal.ofReal (y^2) by fun_prop)
      D.coffset.measurable]
  congr 1
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [sqMark,offset,div_pow,sq_sqrt D.hh.le,div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr D.hh.le)]

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.difference_scale
#print axioms StableHeat.Restart.Zoom.background
#print axioms StableHeat.Restart.Zoom.square

