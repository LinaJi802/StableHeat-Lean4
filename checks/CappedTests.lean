import checks.BeforeHeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {τ : Ω → ℝ} {ρ : Ω × Mark → ℝ≥0∞}
open Joint

variable {c K : ℝ} {φ : ℝ → ℝ}

def Capped (Q : Measure Ω) (τ : Ω → ℝ) (X : Path Ω) (n : ℕ) :=
  ∀ᵐ w ∂Q, ∀ s ∈ Ico (0:ℝ) (τ w), mass (X s w) ≤ n

structure Tested (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (τ : Ω → ℝ) (X : Path Ω) (ξ : Density Ω) (n : ℕ) : Prop where
  cut : Cutoff ℱ T τ
  cap : Capped Q τ X n
  exp : ∀ {f d}, Transit T f d → StoppedLaw Q N T ρ τ (currentExp X f) (previousExp X f)
    (priorCost a X f d ξ) (expJump a X f ξ)

variable (H : Tested Q N T ρ τ X ξ n)
include H in
lemma Tested.floor (hf : Transit T f d) :
    ∃ δ > 0, FloorBefore Q τ (currentExp X f) δ := by
  obtain ⟨F,D,hF,he⟩ := hf.mild
  obtain ⟨B,hB,hb⟩ := hF.base.bound
  refine ⟨Real.exp (-(B*(n:ℝ))),exp_pos _,?_⟩
  filter_upwards [H.cap] with w hw s hs
  have hv : s ∈ Icc (0:ℝ) T := ⟨hs.1,hs.2.le.trans (H.cut.range w).2⟩
  unfold currentExp transform
  rw [(he s hv).1]
  exact exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans
    ((bound_eval _ (hb _)).trans (mul_le_mul_of_nonneg_left (hw _ hs) hB))))

include H in
lemma Tested.linear [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hf : Transit T f d) :
    StoppedLaw Q N T ρ τ (currentEval X f) (previousEval X f)
      (linOffset a X f d ξ) (shock a f ξ) := by
  obtain ⟨δ,hδ,he⟩ := H.floor hf
  exact (H.exp hf).linear C₀ hδ he

include H in
lemma Tested.difference [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (H' : Tested Q N T ρ τ Y ξ' n)
    (C₀ : Balance N Q T ρ) (hf : Transit T (slide a t x φ) (slideOp a t x φ)) :
    StoppedLaw Q N T ρ τ (testNow a t x X Y φ) (testPrior a t x X Y φ)
      (testCost a t x X Y ξ ξ' φ) (testMark a t x ξ ξ' φ) :=
  (H.linear C₀ hf).sub (H'.linear C₀ hf) C₀

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Tested.floor
#print axioms StableHeat.Growth.Sampling.Quadratic.Tested.linear
#print axioms StableHeat.Growth.Sampling.Quadratic.Tested.difference

