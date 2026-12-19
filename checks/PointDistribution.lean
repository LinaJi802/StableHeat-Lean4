import checks.DensityStatement
import checks.MarginalProof
import Mathlib.Probability.IdentDistrib
import checks.Contract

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

def observation (X : Path Ω) (v : Density Ω) (z : ℝ × ℝ) (w : Ω) :=
  (X z.1.toNNReal w,v z.1.toNNReal w z.2)

def pointRead (y : ℝ) (ν : State) :=
  atTop.limUnder fun n => SPDE.M (Mix.grid n) y ν

lemma pointRead_meas (y : ℝ) : Measurable (pointRead y) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun n => SPDE.M (Mix.grid n) y)
    (fun n => (Physical.mM (measurable_id' (α := State))
      (measurable_const (a := Mix.grid n)) (measurable_const (a := y))).stronglyMeasurable)).measurable

theorem state_distribution (ha : a ∈ Ioo (1:ℝ) 2)
    (hn : IsNoise a P 𝓕 N) (S : Solution a P 𝓕 N μ X v)
    (hn' : IsNoise a Q 𝓖 N') (S' : Solution a Q 𝓖 N' μ Y u₀) (t : ℝ≥0) :
    IdentDistrib (X t) (Y t) P Q := by
  obtain ⟨hx,hy,he⟩ := (proposition22 a ha μ hn S).2 hn' S'
  have H : IdentDistrib (fun w r => X r w) (fun w r => Y r w) P Q :=
    ⟨hx.aemeasurable,hy.aemeasurable,he⟩
  exact H.comp (measurable_pi_apply t)

lemma read_observation (ha : a ∈ Ioo (1:ℝ) 2)
    (hn : IsNoise a P 𝓕 N) (S : Solution a P 𝓕 N μ X v) :
    ∀ᵐ z ∂spaceTime, (fun ν => (ν,pointRead z.2 ν)) ∘ X z.1.toNNReal =ᵐ[P]
      observation X v z := by
  have H := (solution_iff (bundle hn) ha).mp S
  have he : Tendsto Mix.grid atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Mix.grid_lim,Eventually.of_forall Mix.grid_pos⟩
  filter_upwards [Statement.density_limit H ha] with z hz
  filter_upwards [hz] with w hw
  have h := (hw.comp he).limUnder_eq
  change (_,pointRead _ _) = (_, _)
  refine Prod.ext rfl ?_
  simp only [Statement.kernel_sub] at h
  exact h

theorem point_distribution (ha : a ∈ Ioo (1:ℝ) 2)
    (hn : IsNoise a P 𝓕 N) (S : Solution a P 𝓕 N μ X v)
    (hn' : IsNoise a Q 𝓖 N') (S' : Solution a Q 𝓖 N' μ Y u₀) :
    ∀ᵐ z ∂spaceTime, IdentDistrib (observation X v z) (observation Y u₀ z) P Q := by
  filter_upwards [read_observation ha hn S,read_observation ha hn' S'] with z hx hy
  have H := (state_distribution ha hn S hn' S' z.1.toNNReal).comp
    (measurable_id'.prodMk (pointRead_meas z.2))
  exact ⟨H.aemeasurable_fst.congr hx,H.aemeasurable_snd.congr hy,
    (Measure.map_congr hx).symm.trans (H.map_eq.trans (Measure.map_congr hy))⟩

end Manuscript

#print axioms Manuscript.state_distribution
#print axioms Manuscript.point_distribution

