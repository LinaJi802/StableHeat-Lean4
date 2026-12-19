import checks.RestrictedPanel

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}

lemma pastView_pack (s) (hi : Integrable f (strip T)) :
    pastView s (pack T f) = pack T (beforeTime s f) := by
  apply Lp.ext
  refine (pastView_ae _ _).trans ((?_ : _ =ᵐ[strip T] beforeTime s f).trans (pack_coe
    (hi.indicator (measurableSet_le measurable_fst measurable_const))).symm)
  filter_upwards [pack_coe hi] with z hz
  simp only [beforeTime,indicator_apply,hz]

theorem past_of_pred [ℱ.IsComplete P] (hu : SPDE.Predictable ℱ u)
    (hi : ∀ᵐ w ∂P, Integrable (Joint.panel u w) (strip T)) :
    PastField ℱ (fun w => pack T (Joint.panel u w)) := by
  intro s _ A hA
  have hm := @pack_meas Ω (ℱ s) (fun w => beforeTime s (Joint.panel u w)) T
    (known_panel hu s)
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hA) ?_
  filter_upwards [hi] with w hw
  simp only [mem_preimage,pastView_pack s hw]

theorem past_sample [IsProbabilityMeasure P] (R : Rain a P ℱ)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T) : PastField ℱ (sampleField R μ T d) := by
  let _ := R.complete
  exact past_of_pred (R.field_pred d μ) ((R.regular ha hd μ).finite T)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.pastView_pack
#print axioms Manuscript.Mesh.past_of_pred
#print axioms Manuscript.Mesh.past_sample

