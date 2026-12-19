import checks.VagueRain

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

variable {E D : Type*} [TopologicalSpace E]
  [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
  [Nonempty D] [StandardBorelSpace D]
  {Y : E → Measure StableHeat.Mark} {g : Measure StableHeat.Mark → D}
variable [MeasurableSpace E] [OpensMeasurableSpace E]
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {τ : Measure (Measure StableHeat.Mark)}
variable {B : Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
  {V : E → B}

lemma prob_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (ν : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (ν.map f).map g = ν.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hg hf

theorem Vague.project (h : Vague Y) (hw : Tendsto ρs atTop (𝓝 ρ))
    (hm : ∀ i, (ρs i : Measure E).map Y = τ) (hv : Continuous V) (hg : Measurable g) :
    Tendsto (fun i => (ρs i).map fun x => (V x,g (Y x))) atTop
      (𝓝 (ρ.map fun x => (V x,g (Y x)))) := by
  obtain ⟨s,hs,k,hk,he⟩ := h.factor hg
  let := hs.to_subtype
  let C := fun x => (V x,listTests s (Y x))
  let H := fun z : B × (↥s → ℝ) => (z.1,k z.2)
  have hc : Continuous C := hv.prodMk (h.coordinate s)
  have hH : Measurable H := measurable_fst.prodMk (hk.comp measurable_snd)
  let σ := τ.map (listTests s)
  have hf (i) : ((ρs i).map C : Measure (B × (↥s → ℝ))).map Prod.snd = σ := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd hc.measurable]
    exact (Measure.map_map (listTests_meas s) h.measurable).symm.trans
      (congrArg (Measure.map (listTests s)) (hm i))
  have hτ : IsFiniteMeasure τ := by rw [← hm 0]; infer_instance
  have hq : (fun x => (V x,g (Y x))) = H ∘ C := by
    ext x
    · rfl
    · exact congrFun he x
  rw [hq]
  simp_rw [← prob_comp _ hc.measurable hH]
  refine weak_map (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw hc)
    hH (fun ε hε => ?_)
  obtain ⟨K,hK,hm',hb⟩ := large_fiber continuous_snd measurable_snd hf hk hε
  exact ⟨K,hK,continuous_fst.continuousOn.prodMk hm',hb⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.prob_comp
#print axioms Manuscript.Mesh.Vague.project

