import checks.SpectrumByEnergy

/-! A version for use with arbitrary (real-time) solutions of the SPDE. -/
noncomputable section
namespace StableHeat
open Set Real MeasureTheory Filter Topology Heat Shooting
open Manuscript.Projection Manuscript.Details

theorem spectral_by_energy : (∀ a ∈ Ioo (1:ℝ) 2, Spectral a) ∧ ContinuousOn Lambda (Ioo 1 2) ∧
    StrictAntiOn Lambda (Ioo 1 2) := by
  refine ⟨?_,continuous_by_trial,strict_by_trial⟩
  intro a ha
  let P := canonical a ha
  refine ⟨fun _ hL _ ht => point_scaling ha hL ht,?_,?_,?_,?_,?_,?_,?_,
    profile_equation ha,ground_simple ha,Lambda_bounds ha,rates ha,
    fun _ hd => point_gap ha hd⟩
  · intro x
    apply (actual_point_limit ha x).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    rw [measureV_point a hL]
  · rw [F_eq ha]; exact P.pos
  · rw [F_eq ha]; exact canonical_even ha
  · rw [F_eq ha]; exact P.falling
  · rw [F_eq ha]; exact P.C2
  · exact explicit_profile_lower ha
  · exact fun _ hl hu => explicit_profile_upper ha ⟨by linarith,hu⟩

end StableHeat

#print axioms StableHeat.spectral_by_energy

