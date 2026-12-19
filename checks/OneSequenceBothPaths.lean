import checks.ProbePayments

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

abbrev ProbeIndex := Side × ℕ × ℕ × ℚ

theorem common_probes [IsProbabilityMeasure Q] (ha : a ∈ Ioo (1:ℝ) 2) (hl : Law a Q)
    (hT : 0 ≤ T) (he : ∀ j : Side, ∀ k l q, j.Fixed a Q (probe k l) (sampleTime T q)) :
    ∃ B : ℕ → ℕ, StrictMono B ∧ ∀ᵐ R ∂Q, ∀ j : Side, j.ProbeLimit a T B R := by
  let F (i : ProbeIndex) := i.1.cutPayment a (probe i.2.1 i.2.2.1) (sampleTime T i.2.2.2)
  let G (i : ProbeIndex) := output i.1.trace (probe i.2.1 i.2.2.1) 0 (sampleTime T i.2.2.2)
  have hh (i : ProbeIndex) : TendstoInMeasure Q (F i) atTop (G i) :=
    Side.converges ha hl (sample_nn hT _) (probe_test _ _) (he _ _ _ _)
  obtain ⟨B,hB,hᵣ⟩ := one_subsequence hh
  exact ⟨B,hB,hᵣ.mono fun R hr j k l q => hr (j,k,l,q)⟩

variable [IsProbabilityMeasure P]

/-- The same increasing sequence works for both equations, every
compact block of probes and every rational time, before conditioning. -/
theorem RandomTwin.probes (H : RandomTwin N X Y u v) :
    ∃ B : ℕ → ℕ, StrictMono B ∧
      ∀ᵐ R ∂P.map (encode N X Y), ∀ j : Side, j.ProbeLimit a 1 B R := by
  have hx := H.high.observed
  have hy := H.low.observed
  have hz := mencode N hx hy
  have hp := respects_encode N hx hy
  have hn := recover_marks N X Y
  refine common_probes H.ha (record_law N hx hy) zero_le_one ?_
  intro j k l q
  cases j
  · exact H.high.fixed (matches_encode Side.high N X Y H.high.cadlag) hz hp hn (probe_test k l)
      (sample_nn zero_le_one q) (sample_le 1 q)
  · exact H.low.fixed (matches_encode Side.low N X Y H.low.cadlag) hz hp hn (probe_test k l)
      (sample_nn zero_le_one q) (sample_le 1 q)

end StableHeat.Restart

#print axioms StableHeat.Restart.common_probes
#print axioms StableHeat.Restart.RandomTwin.probes

