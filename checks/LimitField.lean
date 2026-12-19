import checks.IdentifyIntegral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}
variable [IsProbabilityMeasure Q]
variable [IsProbabilityMeasure P]
variable {u : SPDE.Density Ω} {I : ℝ → Ω → ℝ}

def fieldEquation (N : Noise a P ℱ) (μ : SPDE.State) (T : ℝ) (u : SPDE.Density Ω)
    (φ : ℝ → ℝ) (I : ℝ → Ω → ℝ) :=
  IntegralOn N (tested a φ u) T I ∧
    ∀ᵐ w ∂P, ∀ᵐ t ∂spanTime T, SPDE.pair (u t w) φ = eval μ φ +
      (1/2:ℝ) * (∫ r in Ioc (0:ℝ) t, SPDE.pair (u r w) (lap φ)) + I t w

structure LimitField (N : Noise a P ℱ) (μ : SPDE.State) (T : ℝ) (u : SPDE.Density Ω) : Prop where
  pred : SPDE.Predictable ℱ u
  nonneg : ∀ t w x, 0 ≤ u t w x
  finite : ∀ᵐ w ∂P, Integrable (Joint.panel u w) (strip T)
  mass : Budget P (fun w => ∫ z, Joint.panel u w z ∂strip T) (T * SPDE.mass μ)
  weak : ∀ φ, SPDE.Test φ → ∃ I, fieldEquation N μ T u φ I

theorem PairLaws.equation (h : PairLaws R μ δ F N ρs ρ V Y) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hp : PastField ℱ F) (hu : Reading P ℱ u F) (hφ : SPDE.Test φ)
    (hi : IntegralOn N (tested a φ u) T I) :
    fieldEquation N μ T u φ I := by
  refine ⟨hi,?_⟩
  obtain ⟨_,_,hb⟩ := hφ.lap_bound
  filter_upwards [h.path_limit ha hT hp hu hφ hi,integralPath_ae hT hi,
    hu.represents.pair hφ.meas (HalfLine.supNorm_bound hφ),
    hu.represents.pair hφ.lap_continuous.measurable hb] with w hw h₁ h₂ h₃
  have he : profileDiff μ φ (F w) = integralPath T I w := hw
  have hx := profileDiff_ae μ _ h₂ h₃
  rw [he] at hx
  filter_upwards [hx.symm.trans h₁] with t ht
  linarith

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.PairLaws.equation

