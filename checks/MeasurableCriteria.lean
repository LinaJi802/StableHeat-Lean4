import checks.ScaleCriterion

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

open Classical

def diffLaw (z : State × State) : Measure ℝ :=
  if (z.2 : Measure ℝ) ≤ z.1 then (z.1 : Measure ℝ) - (z.2 : Measure ℝ) else 0

lemma mdiffLaw : Measurable diffLaw := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have he : (fun z => diffLaw z A) = fun z : State × State =>
      if (z.2 : Measure ℝ) ≤ z.1 then (z.1 : Measure ℝ) A - (z.2 : Measure ℝ) A else 0 := by
    funext z
    unfold diffLaw
    split
    · exact Measure.sub_apply hA (by assumption)
    rfl
  rw [he]
  exact Measurable.ite order_meas
    (((Measure.measurable_coe hA).comp (measurable_subtypeVal.comp measurable_fst)).sub
     ((Measure.measurable_coe hA).comp (measurable_subtypeVal.comp measurable_snd))) measurable_const

def passes (d R : ℝ) (z : State × State) :=
  (z.2 : Measure ℝ) ≤ z.1 ∧
  0 < mass z.1 - mass z.2 ∧
  (∫⁻ y, sqMark D.ξ y ∂diffLaw z) / ENNReal.ofReal (mass z.1 - mass z.2) < ∞ ∧
  mass z.1 - mass z.2 ≤ d*D.h^(p a) ∧
  D.weight * eval z.2 (Growth.window (1/32) D.h D.ξ) ≤ R ∧
  D.h⁻¹ * ((∫⁻ y, sqMark D.ξ y ∂diffLaw z) / ENNReal.ofReal (mass z.1 - mass z.2)).toReal ≤ R

lemma mpasses (d R : ℝ) : MeasurableSet {z | D.passes d R z} := by
  have hm : Measurable (fun z : State × State => mass z.1 - mass z.2) :=
    (mass_cont.measurable.comp measurable_fst).sub (mass_cont.measurable.comp measurable_snd)
  have hf := ((Measure.measurable_lintegral (sqMark_meas D.ξ)).comp mdiffLaw).div hm.ennreal_ofReal
  have hg := (SPDE.eval_meas (window_data (by norm_num : (0:ℝ) ≤ 1/32) D.h D.ξ).toBB)
  simp only [passes,Set.ofPred_and]
  exact order_meas.inter ((measurableSet_lt (measurable_const (a := (0:ℝ))) hm).inter
    ((measurableSet_lt hf (measurable_const (a := ∞))).inter ((measurableSet_le hm (measurable_const (a := d*D.h^p a))).inter
      ((measurableSet_le ((hg.comp measurable_snd).const_mul D.weight) (measurable_const (a := R))).inter
        (measurableSet_le (hf.ennreal_toReal.const_mul D.h⁻¹) (measurable_const (a := R)))))))

omit m in
lemma passes_iff (X Y : Path Ω) (w) :
    D.passes d R (X D.S w,Y D.S w) ↔
      (Y D.S w : Measure ℝ) ≤ X D.S w ∧
      0 < capital X Y D.S w ∧
      normalizedPositive X Y (sqMark D.ξ) D.S w < ∞ ∧
      capital X Y D.S w ≤ d * D.h^p a ∧
      D.weight * eval (Y D.S w) (Growth.window (1/32) D.h D.ξ) ≤ R ∧
      D.h⁻¹ * moment2 X Y D.ξ D.S w ≤ R := by
  unfold passes
  apply and_congr_right
  intro ho
  simp only [diffLaw,ite_eq_left ho,capital,normalizedPositive,moment2]

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.mdiffLaw
#print axioms StableHeat.Restart.Zoom.mpasses
#print axioms StableHeat.Restart.Zoom.passes_iff

