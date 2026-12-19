import checks.ZoomInput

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
open Growth Sampling
variable {f g : ℝ → ℝ}

def test (f : ℝ → ℝ) := zoom a D.h D.ξ f

def shiftSpace : ℝ ≃ₜ ℝ where
  toFun := D.offset
  invFun := D.place
  left_inv := D.place_offset
  right_inv := D.offset_place
  continuous_toFun := D.coffset
  continuous_invFun := D.cplace

lemma valid (hf : Test f) : Test (D.test f) := by
  have h : Test (f ∘ D.offset) :=
    ⟨hf.1.comp (by unfold offset; fun_prop),hf.2.comp_homeomorph D.shiftSpace⟩
  exact h.scale D.weight

lemma lap_test (hf : Test f) (x) :
    lap (D.test f) x = D.weight / D.h * lap f (D.offset x) :=
  second_zoom (hf.1.of_le (by norm_num)) D.hh a D.ξ x

lemma lap_weak (hf : Test f) (μ) :
    eval (D.state μ) (lap f) = D.h * eval μ (lap (D.test f)) := by
  rw [D.eval_state μ hf.lap_continuous.measurable]
  unfold SPDE.eval
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only [comp_apply]
    rw [D.lap_test hf,← mul_assoc,mul_div_cancel₀ _ D.hh.ne']

lemma clock_interval (t) : (volume.restrict (Ioc (0:ℝ) t)).map D.clock =
    ENNReal.ofReal D.h⁻¹ • volume.restrict (Ioc D.S (D.clock t)) := by
  have he : D.clock ⁻¹' Ioc D.S (D.clock t) = Ioc 0 t := by
    ext x
    simp only [mem_preimage,mem_Ioc,D.after_iff,D.mono.le_iff_le]
  have hm : (volume : Measure ℝ).map D.clock = ENNReal.ofReal D.h⁻¹ • volume :=
    affine_volume _ D.hh
  rw [←he,←Measure.restrict_map D.cclock.measurable measurableSet_Ioc,hm,Measure.restrict_smul]

lemma integral_clock (t) (hf : IntegrableOn f (Ioc D.S (D.clock t))) :
    (∫ r in Ioc (0:ℝ) t, f (D.clock r)) = D.h⁻¹ * ∫ r in Ioc D.S (D.clock t), f r := by
  have hm : AEStronglyMeasurable f ((volume.restrict (Ioc 0 t)).map D.clock) := by
    rw [D.clock_interval]
    exact hf.aestronglyMeasurable.smul_measure _
  rw [←integral_map D.cclock.measurable.aemeasurable hm,D.clock_interval,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr D.hh.le),smul_eq_mul]

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.valid
#print axioms StableHeat.Restart.Zoom.lap_test
#print axioms StableHeat.Restart.Zoom.lap_weak
#print axioms StableHeat.Restart.Zoom.clock_interval
#print axioms StableHeat.Restart.Zoom.integral_clock

