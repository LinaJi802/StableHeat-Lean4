import checks.UnconditionalRecord
import checks.OneSubsequence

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

def Side.cutPayment (j : Side) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :=
  pay a (boundedField (source a j.field f 0 t) t n)

def Side.ProbeLimit (j : Side) (a T : ℝ) (B : ℕ → ℕ) (R : Record) :=
  ∀ k l q, Tendsto (fun n => j.cutPayment a (probe k l) (sampleTime T q) (B n) R) atTop
    (𝓝 (output j.trace (probe k l) 0 (sampleTime T q) R))

variable [IsProbabilityMeasure Q]

lemma Side.cut_identity (j : Side) (hl : Law a Q) (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    j.cutPayment a f t n ∘ forget Q = Poisson.payment hl.noise
      (boundedField (source a (j.liquid Q) f 0 t) t n) := rfl

lemma Side.converges (ha : a ∈ Ioo (1:ℝ) 2) (hl : Law a Q) (ht : 0 ≤ t)
    (hf : Test f) (h : j.Fixed a Q f t) :
    TendstoInMeasure Q (j.cutPayment a f t) atTop (output j.trace f 0 t) := by
  have hh := h.realize hl
  have hm := field_known 0 t a (j.liquid_pred Q) hf.meas
  have hv := boundedField_limit ha ht hh hm (fun _ _ h' => ite_eq_right h')
  exact hv

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.cut_identity
#print axioms StableHeat.Restart.Side.converges

