import checks.UsualFuture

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

lemma marks_support (hw : Measurable W) (hl : P.map W = Counting.shared a) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂W w, 0 < p.1 ∧ 0 < p.2.2 := by
  let S := {p : StableHeat.Mark | 0 < p.1 ∧ 0 < p.2.2}
  have hs : MeasurableSet S := (show MeasurableSet {p : StableHeat.Mark | 0 < p.1} from
    measurableSet_lt measurable_const measurable_fst).inter
    (show MeasurableSet {p : StableHeat.Mark | 0 < p.2.2} from
      measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
  have he : MeasurableSet {ν : Measure StableHeat.Mark | ∀ᵐ p ∂ν, 0 < p.1 ∧ 0 < p.2.2} := by
    simp_rw [ae_iff]
    exact (Measure.measurable_coe hs.compl) (measurableSet_singleton 0)
  rw [← ae_map_iff hw.aemeasurable he,hl,Counting.shared,ae_map_iff cloud_meas.aemeasurable he]
  exact Cloud.support a

variable [IsProbabilityMeasure P]

def rainOfSplit (hw : Measurable W) (hl : P.map W = Counting.shared a)
    (ha : ∀ t ≥ 0, Measurable[ℱ t] (early t ∘ W))
    (hi : ∀ s ≥ 0, Indep (ℱ s) (future s W) P) :
    Rain a P.completion (augment P ℱ.rightCont) := by
  have hm := hw.comp (mforget P)
  have he : P.completion.map (W ∘ forget P) = Counting.shared a := by
    rw [← Measure.map_map hw (mforget P),(completion_preserves P).map_eq,hl]
  have ho := shared_ordinary hm he
  refine ⟨W ∘ forget P,inferInstance,inferInstance,hm,marks_support hm he,?_,ho.1,ho.2,
    fun _ hs => independent_augment hw (independent_right hw hi hs)⟩
  intro t ht B hB htime
  have h := (Measure.measurable_coe hB).comp (((ha t ht).mono
    (ℱ.le_rightCont t) le_rfl).comp (augment_adapted P ℱ.rightCont t))
  have hh : B ∩ {p : StableHeat.Mark | p.1 ∈ Ioc 0 t} = B :=
    inter_eq_self_of_subset_left htime
  simpa only [Function.comp_def,early,Measure.restrict_apply hB,hh] using h

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.marks_support
#print axioms Manuscript.Mesh.rainOfSplit

