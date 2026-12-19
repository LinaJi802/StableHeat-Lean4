import checks.IntegratedCutoffs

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
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
variable {δ z K : ℝ}

def layerHeat (u v : SPDE.Density Ω) (h a B : ℝ) (p : Site Ω) (t : ℝ × ℝ) :=
  t.1^(-a)*thinKernel u v h t.1 B p t.2

lemma layer_integrable (hu : Predictable ℱ u) (hv : Predictable ℱ v) (ha : 1 < a)
    (hh : 0 < h) (hd : 0 < δ) (p : Site Ω) (B : ℝ) :
    Integrable (layerHeat u v h a B p)
      ((volume.restrict (Ioi δ)).prod (volume : Measure ℝ)) := by
  have hf := integrableOn_Ioi_rpow_of_lt (show -a < -1 by linarith) hd
  have hk := (kernel_budget hh p.1).int
  have hm : Measurable (layerHeat u v h a B p) := (measurable_fst.pow_const _).mul
    (thin_meas hu hv h B measurable_const measurable_fst measurable_snd)
  refine (Integrable.mul_prod hf hk).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (s := Ioi δ) measurableSet_Ioi)] with t ht
  have hp := hd.trans (show δ < t.1 from ht)
  have hz := rpow_nonneg hp.le (-a)
  have h' := thin_bounds u v hh t.1 B p t.2
  rw [layerHeat,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hz h'.1)]
  exact mul_le_mul_of_nonneg_left (h'.2.trans
    (mul_le_of_le_one_right (heat_pos hh _ _).le (by unfold bandInd; split <;> norm_num))) hz

lemma layer_swap (hu : Predictable ℱ u) (hv : Predictable ℱ v) (ha : 1 < a)
    (hh : 0 < h) (hd : 0 < δ) (p : Site Ω) (B : ℝ) :
    cutIntegral u v h δ a B p = ∫ y, ∫ ξ in Ioi δ, layerHeat u v h a B p (ξ,y) := by
  have hi := layer_integrable hu hv ha hh hd p B
  rw [← integral_prod_symm _ hi,integral_prod _ hi,cutIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
  rw [thin,← integral_const_mul]
  rfl

end Details

end Manuscript

#print axioms Manuscript.Details.layer_integrable
#print axioms Manuscript.Details.layer_swap
