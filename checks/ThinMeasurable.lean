import checks.ThinKernel

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
variable {S : Type*} [MeasurableSpace S] {p : S → Site Ω} {f g : S → ℝ}

lemma totalAt_meas (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (hp : Measurable p) (hg : Measurable g) :
    Measurable (fun i => totalAt u v (p i) (g i)) :=
  (hu.meas.add hv.meas).comp ((hp.snd.fst.prodMk hp.snd.snd).prodMk hg)

lemma thin_meas (hu : Predictable ℱ u) (hv : Predictable ℱ v) (h B)
    (hp : Measurable p) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun i => thinKernel u v h (f i) B (p i) (g i)) :=
  Measurable.ite (measurableSet_le measurable_const (mA hu hv hp measurable_const))
    ((show Measurable (fun i => heatTest h (p i).1 (g i)) by unfold heatTest Heat.K; fun_prop).mul
      (band_meas hf (totalAt_meas hu hv hp hg))) measurable_const

lemma thick_meas (hu : Predictable ℱ u) (hv : Predictable ℱ v) (h)
    (hp : Measurable p) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun i => thickKernel u v h (f i) (p i) (g i)) :=
  (show Measurable (fun i => heatTest (2*h) (p i).1 (g i)) by unfold heatTest Heat.K; fun_prop).mul
    ((band_meas hf (totalAt_meas hu hv hp hg)).mul
      (mA hu hv (hg.prodMk hp.snd) measurable_const))

lemma mthin (hu : Predictable ℱ u) (hv : Predictable ℱ v) (h B)
    (hp : Measurable p) (hf : Measurable f) :
    Measurable (fun i => thin u v h (f i) B (p i)) :=
  (thin_meas hu hv h B (hp.comp measurable_fst) (hf.comp measurable_fst) measurable_snd
    ).stronglyMeasurable.integral_prod_right'.measurable

lemma mthick (hu : Predictable ℱ u) (hv : Predictable ℱ v) (h)
    (hp : Measurable p) (hf : Measurable f) :
    Measurable (fun i => thick u v h (f i) (p i)) :=
  (thick_meas hu hv h (hp.comp measurable_fst) (hf.comp measurable_fst) measurable_snd
    ).stronglyMeasurable.integral_prod_right'.measurable

end Details

end Manuscript

#print axioms Manuscript.Details.totalAt_meas
#print axioms Manuscript.Details.thin_meas
#print axioms Manuscript.Details.thick_meas
#print axioms Manuscript.Details.mthin
#print axioms Manuscript.Details.mthick

