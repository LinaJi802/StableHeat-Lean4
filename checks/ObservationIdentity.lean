import checks.NormalizedVector

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

theorem canonical_action (M : Model a) (he : ε ∈ Ioc (0:ℝ) 1) (hs : ε ≤ s)
    (ht : s ≤ T) (hg : Data g) :
    (model_flow M he.1 hs ht hg).evolution (profileVector a ε s g) = profileVector a ε T g := by
  obtain ⟨_,U,h₁,h₂⟩ := profile_action M he.1 hs ht hg
  rw [show profileVector a ε s g = U from
    Lp.ext ((profile_ae M he hs hg).trans h₁.symm)]
  exact Lp.ext (h₂.trans (profile_ae M he (hs.trans ht) hg).symm)

theorem normalized_observation (M : Model a) (he : ε ∈ Ioc (0:ℝ) 1) (hs : ε ≤ s)
    (ht : s ≤ T/exp 1) (hg : Data g) (μ x) :
    (final_flow M he.1 hs ht hg).observe μ x (profileVector a ε s g) =
      terminal μ a ε T x g := by
  let H := final_flow M he.1 hs ht hg
  apply H.observe_agrees μ x (profile_continuous M.ha he.1 H.positive hg)
  change ⇑((model_flow M he.1 hs H.ht hg).evolution _) =ᵐ[m] _
  rw [canonical_action M he hs H.ht hg]
  exact profile_ae M he (hs.trans H.ht) hg

theorem DominatedFlow.independent (H : DominatedFlow Q s T V D)
    (G : DominatedFlow Q s T V I) : H.evolution = G.evolution := by
  apply ContinuousLinearMap.ext
  intro U
  exact dense_inclusion.induction_on (p := fun z => H.evolution z = G.evolution z)
    U (isClosed_eq H.evolution.continuous G.evolution.continuous) (fun F => by
      rw [H.on_tests,G.on_tests]
      exact Lp.ext ((H.output (G.solution F) (G.start F)).trans (G.outcome_ae F).symm))

end StableHeat.Gap

#print axioms StableHeat.Gap.canonical_action
#print axioms StableHeat.Gap.normalized_observation
#print axioms StableHeat.Gap.DominatedFlow.independent

