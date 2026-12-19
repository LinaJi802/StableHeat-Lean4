import checks.TimeExtension

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {f g : ℝ → ℝ}

/-- This countable collection of almost sure tests suffices for the full
segment equation on the completed space. -/
structure Side.Dynamics (j : Side) (a T : ℝ) (Q : Measure Record) : Prop where
  regular : j.Regular T Q
  fixed : ∀ k n q, j.Fixed a Q (probe k n) (sampleTime T q)

theorem Side.Dynamics.segment [IsProbabilityMeasure Q] (h : j.Dynamics a T Q)
    (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T) (hl : Law a Q)
    (hi : ∀ᵐ R ∂Q, j.trace 0 R = μ) :
    Segment hl.noise μ (j.live Q) (j.liquid Q) T := by
  have hp := j.process h.regular hi
  refine hp.segment ha fun f hf => all_times hp ha hf ?_
  exact fun q => all_tests hp ha (sample_nn ht q) (sample_le T q)
    (fun k n => (h.fixed k n q).realize hl) hf

variable [IsProbabilityMeasure P] {I : Type*} [MeasurableSpace I] {B : Ω → I}

theorem Evolution.branches (H : Evolution N X u T) (ht : 0 ≤ T) (h : Matches P j Z X)
    (hz : Measurable Z) (hp : Respects ℱ Z) (hn : marks ∘ Z =ᵐ[P] N.N) (hb : Measurable B) :
    ∀ᵐ i ∂P.map B, j.Dynamics a T (condDistrib Z B P i) := by
  have hf : ∀ᵐ i ∂P.map B, ∀ k n q,
      j.Fixed a (condDistrib Z B P i) (probe k n) (sampleTime T q) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun n => ae_all_iff.mpr fun q =>
      RecordLimit.condition (H.fixed h hz hp hn (probe_test k n)
        (sample_nn ht q) (sample_le T q)) hz hb
  filter_upwards [transfer_regular hz hb (h.regular hz H.toInput),hf] with i hr h'
  exact ⟨hr,h'⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.Dynamics.segment
#print axioms StableHeat.Restart.Evolution.branches

