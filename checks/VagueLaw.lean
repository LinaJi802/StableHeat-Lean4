import checks.VagueCoordinate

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

theorem Vague.large (h : Vague Y) (hm : ∀ i, (ρs i : Measure E).map Y = τ)
    (hg : Measurable g) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, IsClosed K ∧ ContinuousOn (g ∘ Y) K ∧ ∀ n, (ρs n : Measure E) Kᶜ ≤ ε := by
  obtain ⟨s,hs,k,hk,he⟩ := h.factor hg
  let := hs.to_subtype
  let p := listTests s ∘ Y
  let σ := (ρs 0 : Measure E).map p
  have hf (i) : (ρs i : Measure E).map p = σ := by
    unfold σ p
    rw [← Measure.map_map (listTests_meas s) h.measurable,
      ← Measure.map_map (listTests_meas s) h.measurable,hm i,hm 0]
  rw [he]
  exact large_fiber (h.coordinate s) ((listTests_meas s).comp h.measurable) hf hk hε

variable [HasOuterApproxClosed E]

theorem Vague.adjoin (hw : Tendsto ρs atTop (𝓝 ρ))
    (h : Vague Y) (hm : ∀ i, (ρs i : Measure E).map Y = τ) (hg : Measurable g) :
    Tendsto (fun i => (ρs i).map fun x => (x,g (Y x))) atTop
      (𝓝 (ρ.map fun x => (x,g (Y x)))) := by
  apply weak_map hw (measurable_id'.prodMk (hg.comp h.measurable))
  intro ε hε
  obtain ⟨K,hK,hc,hb⟩ := h.large hm hg hε
  exact ⟨K,hK,continuous_id.continuousOn.prodMk hc,hb⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Vague.large
#print axioms Manuscript.Mesh.Vague.adjoin

