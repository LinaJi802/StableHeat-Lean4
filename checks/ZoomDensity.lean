import checks.ZoomState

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

lemma represents (hm : Measurable f)
    (he : (μ : Measure ℝ) = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    (D.state μ : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (D.densityFactor * f (D.place y)) := by
  rw [D.state_raw,he]
  refine (Measure.ext_iff_lintegral _).mpr fun V hV => ?_
  have hf := hm.ennreal_ofReal
  have hu : Measurable (fun x => ENNReal.ofReal (f x) * V (D.offset x)) :=
    hf.mul (hV.comp D.coffset.measurable)
  have hh : Measurable (fun y => ENNReal.ofReal (D.densityFactor * f (D.place y))) :=
    (measurable_const.mul (hm.comp D.cplace.measurable)).ennreal_ofReal
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hV D.coffset.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hf (show Measurable (fun y => V (D.offset y))
      from hV.comp D.coffset.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hh hV]
  simp only [Pi.mul_apply]
  rw [Levy.affine_lintegral D.root_pos D.ξ hu,← mul_assoc,
    ← ENNReal.ofReal_mul D.weight_pos.le,←D.density_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  change _ * (_ * V (D.offset (D.place y))) = _
  rw [D.offset_place,ENNReal.ofReal_mul D.density_pos.le,mul_assoc]
  rfl

def path (X : Path Ω) : Path Ω := fun t w => D.state (X (D.clock t) w)
def field (u : Density Ω) : Density Ω :=
  fun t w y => D.densityFactor * u (D.clock t) w (D.place y)

lemma observed (hx : Observed ℱ X) : Observed (D.filtration ℱ) (D.path X) :=
  fun _ ht => D.state_meas.comp (hx _ (D.clock_nn ht))

lemma pred_clock (ℱ : Filtration ℝ m) :
    Measurable[pred (D.filtration ℱ),pred ℱ] (Prod.map D.clock id) := by
  let _ := pred (D.filtration ℱ)
  refine measurable_generateFrom ?_
  rintro _ ⟨s,A,hA,rfl⟩
  have ha : MeasurableSet[D.filtration ℱ (D.elapsed s)] A := by
    change MeasurableSet[ℱ (D.clock (D.elapsed s))] A
    rw [D.clock_elapsed]
    exact hA
  refine MeasurableSpace.measurableSet_generateFrom ⟨_,_,ha,?_⟩
  ext p
  change (s < D.clock p.1 ∧ p.2 ∈ A) ↔ D.elapsed s < p.1 ∧ p.2 ∈ A
  rw [←D.mono_inv.lt_iff_lt,D.elapsed_clock]

lemma predictable (hu : Predictable ℱ u) : Predictable (D.filtration ℱ) (D.field u) := by
  let _ := pred (D.filtration ℱ)
  exact measurable_const.mul (hu.comp ((D.pred_clock ℱ).prodMap D.cplace.measurable))

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.represents
#print axioms StableHeat.Restart.Zoom.observed
#print axioms StableHeat.Restart.Zoom.pred_clock
#print axioms StableHeat.Restart.Zoom.predictable

