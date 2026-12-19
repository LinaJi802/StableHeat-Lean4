import checks.LogMomentChain
import checks.StrictAverage
import checks.BothProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

/-- Lemma 2.8 from the two compensated jump martingales and the exact mark loss. -/
theorem lemma28_by_jumps : Lemma28.{u} := by
  intro a ha f hf
  rw [(Projection.profile_def ha).mp hf]
  refine ⟨normalized_unique ha,?_⟩
  intro φ hφ μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy
  obtain ⟨E⟩ := ground ha
  rw [(normalized_iff ha E).mp hφ]
  have hu := (dynamics_iff hn ha).mp hx
  have hv := (dynamics_iff hn ha).mp hy
  apply lt_of_eq_of_lt _ (Details.geometric_from_jumps hu hv ha E hτ T)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  exact congrArg (_ * ·) (geometric_eq ha E hx.2.2.1 hy.2.2.1 hh.1)

/-- Lemma 2.9 via analytic continuation on the compact simplex and strict separation.
The truncation uses the actual pairing with F. -/
theorem lemma29_by_continuation : Lemma29.{u} := by
  intro a ha f hf φ hφ μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy K hk ξ hξ
  obtain ⟨E⟩ := ground ha
  rw [(Projection.profile_def ha).mp hf] at hφ ⊢
  rw [(normalized_iff ha E).mp hφ]
  obtain ⟨C,hC,h⟩ := Details.strict_average SPDE.spatialWeight T ((dynamics_iff hn ha).mp hx) ((dynamics_iff hn ha).mp hy)
    ha E hτ hk hξ
  refine ⟨C,hC,fun r hr => ?_⟩
  simp only [Projection.raw_rho ha,geometric_eq ha E hx.2.2.1 hy.2.2.1 hr,smallTotal_eq ha]
  exact h r hr

end Manuscript

#print axioms Manuscript.lemma28_by_jumps
#print axioms Manuscript.lemma29_by_continuation

