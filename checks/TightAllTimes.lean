import checks.AmbientSamples
import checks.UniformTightness

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {p : StableHeat.Mark} {i j n : ℕ} {K : Set StableHeat.Mark} {ν : Measure StableHeat.Mark}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d : ℝ} {R : Rain a P ℱ} {δ : ℕ → ℝ} {μ : SPDE.State}
  [IsProbabilityMeasure P]

lemma enclosed_tight (R : Rain a P ℱ) (hε : 0 < ε) :
    ∃ C : Set Packets, IsCompact C ∧ P.real {w | enclose (R.N w) ∉ C} ≤ ε := by
  let L := P.map (enclose ∘ R.N)
  obtain ⟨C,hC,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := L)) _ (ENNReal.ofReal_pos.mpr hε)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h L (mem_singleton _))
  rw [ENNReal.toReal_ofReal hε.le] at he
  refine ⟨C,hC,?_⟩
  have hh : L.real Cᶜ ≤ ε := he
  unfold L at hh
  rw [map_measureReal_apply (enclose_meas.comp R.measurable)
    hC.measurableSet.compl] at hh
  exact hh

theorem samples_compact (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hε : 0 < ε) :
    ∃ K : Set SampleSpace, IsCompact K ∧
      ∀ d > 0, P.real {w | sampling R μ d w ∉ K} ≤ ε := by
  obtain ⟨C,hC,h⟩ := enclosed_tight R (half_pos hε)
  choose D hD hd using fun n : ℕ => uniform_tight R ha μ (Nat.cast_nonneg n)
    (mul_pos hε (step_pos (n+1+1)))
  refine ⟨_,(isCompact_univ_pi hD).prod hC,fun d hpos => ?_⟩
  let A (i : ℕ) := {w | sampleField R μ i d w ∉ D i}
  have hs : {w | sampling R μ d w ∉ (univ.pi D) ×ˢ C} ⊆
      (⋃ i, A i) ∪ {w | enclose (R.N w) ∉ C} := by
    intro w hw
    by_contra he
    apply hw
    exact ⟨fun i _ => Classical.byContradiction fun hi => he (.inl (mem_iUnion.mpr ⟨i,hi⟩)),
      Classical.byContradiction fun hw => he (.inr hw)⟩
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add (failure_union hε A (fun i => hd i d hpos)) h).trans_eq (add_halves ε)))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.enclosed_tight
#print axioms Manuscript.Mesh.samples_compact

