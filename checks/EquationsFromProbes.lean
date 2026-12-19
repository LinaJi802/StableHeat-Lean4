import checks.OneSequenceBothPaths
import checks.IdentificationOnSamples

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Joint Paper
variable {j : Side} {Q : Measure Record} {Z : Ω → Record} {f : ℝ → ℝ}
  {B : ℕ → ℕ}

variable [IsProbabilityMeasure Q]

/-- On a conditional law, the finite test identities follow from
pathwise finiteness of the panel mass and the same bounded sums. -/
lemma Side.segment_from_probes (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hl : Law a Q) (hr : j.Regular T Q) (hi : ∀ᵐ R ∂Q, j.trace 0 R = μ)
    (hB : StrictMono B) (he : ∀ᵐ R ∂Q, j.ProbeLimit a T B R) :
    Segment hl.noise μ (j.live Q) (j.liquid Q) T := by
  have hp := j.process hr hi
  refine hp.segment ha fun f hf => all_times hp ha hf ?_
  intro q
  have ht := sample_nn hT q
  have hu := sample_le T q
  refine all_tests hp ha ht hu ?_ hf
  intro k l
  have hm := field_known 0 (sampleTime T q) a hp.predictable (probe_test k l).meas
  exact boundedField_identifies hl.noise ha ht hm (hp.finite ha le_rfl hu (probe_test k l))
    (fun _ _ h => ite_eq_right h) hB (he.mono fun _ h => h k l q)

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.segment_from_probes

