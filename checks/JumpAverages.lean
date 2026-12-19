import checks.JumpTerms
import checks.JumpStatements

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders
open StableHeat
variable {a s τ T h x y D A b δ L r u v z : ℝ} {μ : State} {f g : ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v₀ : Density Ω}
variable (q : Jump.Tune)

lemma pointwise_estimate (ha : a ∈ Ioo (1:ℝ) 2) : PointwiseEstimate a := by
  intro δ hδ L hL h hh f g hf hg x
  let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
  have hu := hf.internal
  have hv := hg.internal
  change Integrable (markTerm a q.δ q.L h x f g) _ ∧
    Integrable (mainTerm a q.δ q.L h x f g) ∧
    compensator a q.δ q.L h x f g ≤ 512*scalar a q.δ q.L h x f g + _
  rw [markTerm_eq q,compensator_eq q ha hh hu hv,scalar_eq q ha hh hu hv,total_eq,
    show mainTerm a q.δ q.L h x f g = q.scalar a h x f g from funext (mainTerm_eq q ha hh hu hv x)]
  exact ⟨(q.charge_budget ha hh hu hv x).int,(q.scalar_bound ha.1 hh hu hv x).int,
    q.compensator ha hh hu hv x⟩

lemma both_terms (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h)
    (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N μ X u₀) (hy : Solution a P 𝓕 N μ Y v₀) (T) :
    atSite u₀ v₀ (compensator a q.δ q.L h) =ᵐ[averageMeasure P τ T]
        q.Jₛ a h (extendD u₀) (extendD v₀) ∧
    atSite u₀ v₀ (scalar a q.δ q.L h) =ᵐ[averageMeasure P τ T]
        q.Sₛ a h (extendD u₀) (extendD v₀) := by
  have hu := Bands.site_slices SPDE.spatialWeight ((dynamics_iff hn ha).mp hx) hτ T
  have hv := Bands.site_slices SPDE.spatialWeight ((dynamics_iff hn ha).mp hy) hτ T
  constructor
  · filter_upwards [hu,hv] with w hw hw'
    exact compensator_eq q ha hh hw.slice hw'.slice w.1
  · filter_upwards [hu,hv] with w hw hw'
    exact scalar_eq q ha hh hw.slice hw'.slice w.1

end Remainders

end Manuscript

#print axioms Manuscript.Remainders.pointwise_estimate
#print axioms Manuscript.Remainders.both_terms

