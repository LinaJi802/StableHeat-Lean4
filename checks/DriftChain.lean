import checks.RemainderCost

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

theorem chain_mean [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Process Q N T ρ X X₀ D J)
    (hy : Process Q N T ρ Y Y₀ E K) (hu : Trace Q ℱ T U U₀) (hj : Changes Q N T U U₀ I)
    (hl : Trace Q ℱ T L L₀) (hm : Trace Q ℱ T M M₀)
    (hc : Dominates Q 0 T C (err X Y U L M) (twoSquares X Y)) :
    Mean Q ℱ a T U (derived ρ L₀ M₀ I D J E K) := by
  have h₁ := hl.carry le_rfl le_rfl hx.mean.int
  have h₂ := hm.carry le_rfl le_rfl hy.mean.int
  have h₃ := (cost_identity C₀ hx hy hu hj hl hm hc le_rfl C₀.time le_rfl
    (Weight.const ℱ Q 0 0) (ae_of_all _ fun _ => le_rfl)).1
  refine Mean.of_nonnegative hu ((h₁.add h₂).add h₃) fun s t hs hst ht W hw hn => ?_
  obtain ⟨h₄,h₅⟩ := cost_identity C₀ hx hy hu hj hl hm hc hs hst ht hw hn
  have h₆ := h₁.mono_measure (roll_le Q a hs ht)
  have h₇ := h₂.mono_measure (roll_le Q a hs ht)
  unfold derived
  rw [bill_add (G := fun q => pastValue L₀ q * D q + pastValue M₀ q * E q) hw
    (h₆.add h₇) h₄,bill_add hw h₆ h₇,h₅]
  ring

def twice (U L : Track Ω) (s : ℝ) (w : Ω) := 2 * U s w * L s w

lemma Trace.twice (hu : Trace Q ℱ T U U₀) (hl : Trace Q ℱ T L L₀) :
    Trace Q ℱ T (Quadratic.twice U L) (Quadratic.twice U₀ L₀) :=
  hu.pair hl (f := fun x l => 2*x*l) ((continuous_const.mul continuous_fst).mul continuous_snd)

omit m in
lemma sq_err (X Y U L M : Track Ω) (w : Ω) (s t : ℝ) :
    err X Y (mainSquare U) (twice U L) (twice U M) w s t =
    2 * U s w * err X Y U L M w s t + sqEdge U w s t := by
  unfold err linear twice sqEdge move mainSquare
  ring

omit m in
lemma sq_derived (ρ : Ω × Mark → ℝ≥0∞) (U₀ L₀ M₀ : Track Ω) (I D J E K : Fee Ω) :
    derived ρ (twice U₀ L₀) (twice U₀ M₀) (sqJump U₀ I) D J E K =
      secondBill ρ U₀ (derived ρ L₀ M₀ I D J E K) I := by
  funext q
  unfold secondBill derived bracket sqJump impulse diffMark pastValue twice
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.chain_mean
#print axioms StableHeat.Growth.Sampling.Quadratic.sq_err
#print axioms StableHeat.Growth.Sampling.Quadratic.sq_derived

