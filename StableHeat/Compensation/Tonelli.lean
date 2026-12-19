import StableHeat.Compensation.Full
import StableHeat.SPDE.Density

/-! Order of integration in the joint measure of time, space,
probability space and individual jump size. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ} {D : Set Mark}
  {A : Set (Ω × Mark)} {H : Ω × Mark → ℝ≥0∞}
open SPDE

omit [IsProbabilityMeasure P] in
theorem intensity_tonelli [SFinite P] (a : ℝ) (hm : Measurable H) :
    (∫⁻ q, H q ∂P.prod (intensity a)) =
    ∫⁻ z, ∫⁻ w, ∫⁻ r, H (w,z.1,z.2,r) ∂nu a ∂P ∂spacetime := by
  have hu : Measurable (fun p => ∫⁻ w, H (w,p) ∂P) :=
    (hm.comp measurable_swap).lintegral_prod_right'
  have hv : Measurable (fun z : ℝ × ℝ => ∫⁻ w, ∫⁻ r, H (w,z.1,z.2,r) ∂nu a ∂P) :=
    (hm.comp (measurable_fst.snd.prodMk (measurable_fst.fst.fst.prodMk
      (measurable_fst.fst.snd.prodMk measurable_snd)))).lintegral_prod_right'.lintegral_prod_right'
  rw [lintegral_prod_symm _ hm.aemeasurable,spacetime,lintegral_prod _ hv.aemeasurable]
  refine (lintegral_prod (μ := volume.restrict (Ioi (0:ℝ))) (ν := volume.prod (nu a))
    _ hu.aemeasurable).trans ?_
  refine lintegral_congr fun t => ?_
  refine (lintegral_prod _
    (hu.comp ((measurable_const (a := t)).prodMk measurable_id')).aemeasurable).trans ?_
  refine lintegral_congr fun x => ?_
  exact lintegral_lintegral_swap (hm.comp (measurable_snd.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))).aemeasurable

end StableHeat.Poisson
