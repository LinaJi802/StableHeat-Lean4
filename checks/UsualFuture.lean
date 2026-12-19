import checks.FutureSigmaLemma

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {P : Measure Ω}
  {a s t T : ℝ} {W : Ω → Measure StableHeat.Mark} {A : ∀ n : ℕ, Ω → Lone n}
  {b : ℕ → ℝ}

lemma independent_right [IsProbabilityMeasure P] (hw : Measurable W)
    (hi : ∀ s ≥ 0, Indep (ℱ s) (future s W) P) (hs : 0 ≤ s) :
    Indep (ℱ.rightCont s) (future s W) P := by
  obtain ⟨b,ha,hb,ht⟩ := exists_seq_strictAnti_tendsto s
  apply Indep.symm
  refine indep_of_indep_of_le_left
    (indep_iSup_of_monotone (m := fun n => future (b n) W) (fun n => ?_)
      (fun n => ((later_meas (b n)).comp hw).comap_le) (ℱ.rightCont.le s)
      ((future_anti W).comp ha.antitone)) (future_exhaust W hb ht ha.antitone)
  apply indep_of_indep_of_le_right (hi (b n) (hs.trans (hb n).le)).symm
  rw [Filtration.rightCont_eq]
  exact iInf_le_of_le (b n) (iInf_le _ (hb n))

lemma independent_augment (hw : Measurable W)
    (hi : Indep (ℱ s) (future s W) P) :
    Indep (augment P ℱ s) (future s (W ∘ forget P)) P.completion := by
  rw [Indep_iff] at hi ⊢
  intro B G hB hG
  obtain ⟨C,hC,hBC⟩ := augment_event P ℱ hB
  obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hG
  have hg := ((later_meas s).comp hw) hD
  have hx := hi C _ hC (MeasurableSpace.measurableSet_comap.mpr ⟨D,hD,rfl⟩)
  rw [measure_congr (hBC.inter .rfl),measure_congr hBC]
  have he := completion_preserves P
  rw [← he.measure_preimage (ℱ.le s _ hC).nullMeasurableSet,
    ← he.measure_preimage hg.nullMeasurableSet,
    ← he.measure_preimage ((ℱ.le s _ hC).inter hg).nullMeasurableSet] at hx
  exact hx

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.independent_right
#print axioms Manuscript.Mesh.independent_augment

