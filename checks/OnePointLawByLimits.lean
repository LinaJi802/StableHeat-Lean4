import checks.PointDistribution
import checks.SecondMarginalProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

variable {a s τ b c C J η h x y : ℝ} {μ : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω}
  {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {𝓖 : Filtration ℝ≥0 m'} {N' : Ω' → Measure Mark} {Y : Path Ω'} {u₀ : Density Ω'}

theorem state_law_by_limits (ha : a ∈ Ioo (1:ℝ) 2)
    (hn : IsNoise a P 𝓕 N) (S : Solution a P 𝓕 N μ X v)
    (hn' : IsNoise a Q 𝓖 N') (S' : Solution a Q 𝓖 N' μ Y u₀) (t : ℝ≥0) :
    IdentDistrib (X t) (Y t) P Q := by
  obtain ⟨hx,hy,he⟩ := (proposition22_by_approximation a ha μ hn S).2 hn' S'
  have H : IdentDistrib (fun w r => X r w) (fun w r => Y r w) P Q :=
    ⟨hx.aemeasurable,hy.aemeasurable,he⟩
  exact H.comp (measurable_pi_apply t)

theorem point_law_by_limits (ha : a ∈ Ioo (1:ℝ) 2)
    (hn : IsNoise a P 𝓕 N) (S : Solution a P 𝓕 N μ X v)
    (hn' : IsNoise a Q 𝓖 N') (S' : Solution a Q 𝓖 N' μ Y u₀) :
    ∀ᵐ z ∂spaceTime, IdentDistrib (observation X v z) (observation Y u₀ z) P Q := by
  filter_upwards [read_observation ha hn S,read_observation ha hn' S'] with z hx hy
  have H := (state_law_by_limits ha hn S hn' S' z.1.toNNReal).comp
    (measurable_id'.prodMk (pointRead_meas z.2))
  exact ⟨H.aemeasurable_fst.congr hx,H.aemeasurable_snd.congr hy,
    (Measure.map_congr hx).symm.trans (H.map_eq.trans (Measure.map_congr hy))⟩

end Manuscript

#print axioms Manuscript.state_law_by_limits
#print axioms Manuscript.point_law_by_limits

