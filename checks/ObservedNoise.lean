import checks.HistoryByTime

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

lemma observed_fields (ha : ∀ i, Measurable (A i)) (hw : Measurable W)
    (P : Measure Ω) (i : ℕ) :
    PastField (augment P (observation ha hw).rightCont) (A i ∘ forget P) := by
  intro s hs
  have hm := (measurable_pi_apply i).comp (historyAt_meas ha hw hs).fst
  exact (hm.mono ((observation ha hw).le_rightCont s) le_rfl).comp
    (augment_adapted P (observation ha hw).rightCont s)

lemma observation_free (ha : ∀ i, Measurable (A i)) (hw : Measurable W)
    (hi : ∀ s ≥ 0, splitAtTime s P (views s A) W) (hs : 0 ≤ s) :
    Indep (observation ha hw s) (future s W) P := by
  rw [observation_eq ha hw hs]
  exact hi s hs

variable [IsProbabilityMeasure P]

def observed_noise (ha : ∀ i, Measurable (A i)) (hw : Measurable W)
    (hl : P.map W = Counting.shared a)
    (hi : ∀ s ≥ 0, splitAtTime s P (views s A) W) :
    Noise a P.completion (augment P (observation ha hw).rightCont) :=
  (rainOfSplit hw hl (fun _ hs => (historyAt_meas ha hw hs).snd)
    (fun _ hs => observation_free ha hw hi hs)).toNoise

lemma observed_law (ha : ∀ i, Measurable (A i)) (hw : Measurable W)
    (hl : P.map W = Counting.shared a)
    (hi : ∀ s ≥ 0, splitAtTime s P (views s A) W) :
    P.map (record A W) = P.completion.map
      (record (fun i => A i ∘ forget P) (observed_noise ha hw hl hi).N) := by
  change P.map (record A W) = P.completion.map (record A W ∘ forget P)
  rw [← Measure.map_map (record_meas ha hw) (mforget P),(completion_preserves P).map_eq]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.observed_fields
#print axioms Manuscript.Mesh.observation_free
#print axioms Manuscript.Mesh.observed_noise
#print axioms Manuscript.Mesh.observed_law

