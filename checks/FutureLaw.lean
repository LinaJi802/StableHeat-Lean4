import checks.EnvelopeStatement
import checks.PackingProof
import checks.TiltedLaw
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Ordered
variable {a d B K β b c η L x v z R : ℝ} {J i : ℕ} {μ ν : State}
  {U : Selection.Rule} {p q : Mark} {S A : Finset Mark}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark}
variable {r w cStar : ℝ} {X₀ Y₀ : State}

theorem pulled_bias {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {p : Measure E} {q : Measure G} {f : E → G} {g : G → ℝ≥0∞}
    (h : MeasurePreserving f p q) (hg : Measurable g) :
    MeasurePreserving f (p.withDensity (g ∘ f)) (q.withDensity g) := by
  have hc : IdentDistrib f id p q :=
    ⟨h.measurable.aemeasurable,measurable_id.aemeasurable,h.map_eq.trans Measure.map_id.symm⟩
  have hd := (Scales.change_measure hc hg).map_eq
  rw [Measure.map_id] at hd
  exact ⟨h.measurable,hd⟩

omit [IsProbabilityMeasure P] in
theorem future_difference (hn : IsNoise a P 𝓕 N) (d : ℝ) (X₀ Y₀ : State) {s : ℝ} (hs : 0 ≤ s)
    (w : Ω) :
    difference ((build a).process N X₀ d) ((build a).process N Y₀ d) s w =
      Cut.excess a d X₀ Y₀ s ((bundle hn).extend.config w) := by
  change SPDE.mass (Cut.state a d X₀ s.toNNReal ((bundle hn).extend.config w)) -
    SPDE.mass (Cut.state a d Y₀ s.toNNReal ((bundle hn).extend.config w)) = _
  rw [Real.coe_toNNReal _ hs]
  rfl

theorem future_law (hn : IsNoise a P 𝓕 N) (d : ℝ) (X₀ Y₀ : State) (r : ℝ) :
    MeasurePreserving (bundle hn).extend.config
      (sizeBias P ((build a).process N X₀ d) ((build a).process N Y₀ d) r)
      (Cut.biased a d X₀ Y₀ r) := by
  unfold sizeBias
  simp_rw [future_difference hn d X₀ Y₀ zero_le_one]
  have hp := pulled_bias (bundle hn).extend.config_law
    ((Cut.mexcess a d X₀ Y₀ 1).div_const r).ennreal_ofReal
  exact hp

end Marks

end Manuscript

#print axioms Manuscript.Marks.pulled_bias
#print axioms Manuscript.Marks.future_law
#print axioms Manuscript.Marks.future_difference

