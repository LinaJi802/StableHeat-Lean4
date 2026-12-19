import checks.FieldRestrictions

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

def pastRecord (s : ℝ) (z : JointRecord) : JointRecord :=
  (fun i => pastView s (z.1 i),early s z.2)

lemma pastRecord_meas (s) : Measurable (pastRecord s) :=
  (views_meas (A := fun i (x : JointRecord) => x.1 i) s
    (fun i => (measurable_pi_apply i).comp measurable_fst)).prodMk
    ((early_borel s).comp measurable_snd)

lemma pastRecord_pastRecord (hst : s ≤ t) (z : JointRecord) : pastRecord s (pastRecord t z) = pastRecord s z :=
  Prod.ext (funext fun i => view_view hst (z.1 i)) (early_early hst _)

def historyAt (s : ℝ) (A : ∀ n : ℕ, Ω → Lone n) (W : Ω → Measure StableHeat.Mark) :=
  pastRecord s ∘ record A W

def observation (ha : ∀ i, Measurable (A i)) (hw : Measurable W) : Filtration ℝ m where
  seq t := MeasurableSpace.comap (historyAt (max 0 t) A W) inferInstance
  mono' := by
    intro s t hst
    let M := MeasurableSpace.comap (historyAt (max 0 t) A W) inferInstance
    have hm : Measurable[M] (historyAt (max 0 t) A W) := measurable_iff_comap_le.mpr le_rfl
    have he : historyAt (max 0 s) A W = pastRecord (max 0 s) ∘ historyAt (max 0 t) A W :=
      funext fun x => (pastRecord_pastRecord (max_le_max le_rfl hst) (record A W x)).symm
    change MeasurableSpace.comap (historyAt (max 0 s) A W) _ ≤ M
    rw [he]
    exact ((pastRecord_meas _).comp hm).comap_le
  le' t := ((pastRecord_meas _).comp (record_meas ha hw)).comap_le

lemma observation_eq (ha : ∀ i, Measurable (A i)) (hw : Measurable W) (hs : 0 ≤ s) :
    observation ha hw s = MeasurableSpace.comap (historyAt s A W) inferInstance := by
  change MeasurableSpace.comap (historyAt (max 0 s) A W) _ = _
  rw [max_eq_right hs]

lemma historyAt_meas (ha : ∀ i, Measurable (A i)) (hw : Measurable W) (hs : 0 ≤ s) :
    Measurable[observation ha hw s] (historyAt s A W) :=
  measurable_iff_comap_le.mpr (observation_eq ha hw hs).ge

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.pastRecord_pastRecord
#print axioms Manuscript.Mesh.observation_eq
#print axioms Manuscript.Mesh.historyAt_meas

