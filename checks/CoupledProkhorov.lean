import checks.TwoCutoffSamples

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

variable [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure Space} {ρs : ℕ → ProbabilityMeasure Space}


scoped instance duoBorel : BorelSpace Space := Prod.borelSpace
scoped instance duoOpen : OpensMeasurableSpace Space := inferInstance

def laws (R : Rain a P ℱ) (μ : SPDE.State) (δ η : ℕ → ℝ) (n : ℕ) :=
  law R μ (δ n) (η n)

lemma laws_compact (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State)
    (hd : ∀ n, 0 < δ n) (he : ∀ n, 0 < η n) :
    IsCompact (closure (range (laws R μ δ η))) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨C,hC,h⟩ := draw_compact R ha μ (ENNReal.ofReal_pos.mp hr)
  refine ⟨C,hC,fun L ⟨q,⟨i,hi⟩,hq⟩ => ?_⟩
  rw [← hq,← hi,laws,law_measure,Measure.map_apply
    (draw_meas _ _ _ _) hC.measurableSet.compl,← ofReal_measureReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_le_ofReal (h _ (hd i) _ (he i))).trans hr'.le

theorem extract (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State)
    (hd : ∀ n, 0 < δ n) (he : ∀ n, 0 < η n) :
    ∃ (κ : ℕ → ℕ) (ρ : ProbabilityMeasure Space), StrictMono κ ∧
      Tendsto (laws R μ (δ ∘ κ) (η ∘ κ)) atTop (𝓝 ρ) := by
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure Space) :=
    instMetrizableSpaceProbabilityMeasure _
  obtain ⟨ρ,_,κ,hk,h⟩ := (laws_compact R ha μ hd he).tendsto_subseq
    (x := laws R μ δ η) (fun i => subset_closure (mem_range_self i))
  exact ⟨κ,ρ,hk,h⟩

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.laws_compact
#print axioms Manuscript.Mesh.Coupled.extract

