import checks.PastRectangle

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ D : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [MeasurableSpace D] {P : Measure Ω} {Q : Measure Δ}
  {U : Ω → D} {W : Ω → Measure StableHeat.Mark} {U' : Δ → D} {W' : Δ → Measure StableHeat.Mark}
  {C G : Set (Measure StableHeat.Mark)} {s t : ℝ} {a : ℝ}

lemma split_map (s) (P : Measure Ω) (hu : Measurable U) (hw : Measurable W) :
    splitAtTime s (P.map (fun w => (U w,W w))) Prod.fst Prod.snd ↔ splitAtTime s P U W := by
  unfold splitAtTime
  rw [indepFun_iff_measure_inter_preimage_eq_mul,indepFun_iff_measure_inter_preimage_eq_mul]
  have hm := hu.prodMk hw
  have hh : Measurable (fun w : D × Measure StableHeat.Mark => (w.1,early s w.2)) :=
    measurable_fst.prodMk ((early_borel _).comp measurable_snd)
  have hg : Measurable (later s ∘ (Prod.snd : D × Measure StableHeat.Mark → _)) :=
    (later_meas _).comp measurable_snd
  constructor <;> intro h B F hb hf
  · have h' := h B F hb hf
    rw [Measure.map_apply hm ((hh hb).inter (hg hf)),Measure.map_apply hm (hh hb),
      Measure.map_apply hm (hg hf)] at h'
    exact h'
  · rw [Measure.map_apply hm ((hh hb).inter (hg hf)),Measure.map_apply hm (hh hb),
      Measure.map_apply hm (hg hf)]
    exact h B F hb hf

lemma split_transfer (s) (hu : Measurable U) (hw : Measurable W)
    (hu' : Measurable U') (hw' : Measurable W')
    (he : P.map (fun w => (U w,W w)) = Q.map (fun w => (U' w,W' w))) :
    splitAtTime s P U W ↔ splitAtTime s Q U' W' := by
  rw [← split_map s P hu hw,he,split_map s Q hu' hw']

lemma split_of_past {ℱ : Filtration ℝ m} (R : Rain a P ℱ) (hs : 0 ≤ s)
    (hu : Measurable[ℱ s] U) : splitAtTime s P U R.N :=
  indep_of_indep_of_le_left (R.future s hs) (hu.prodMk (R.early_meas hs)).comap_le

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.split_transfer
#print axioms Manuscript.Mesh.split_of_past

