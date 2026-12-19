import checks.MeanLoss

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Conditional zero expectation is used at each fixed right endpoint,
tested only against Aᵤ. No unconditional assertion about an unbounded
local martingale is needed. -/

structure Windows (Ω : Type*) where
  T : Ω → ℝ
  B : Ω → ℝ → ℝ
  Y : Ω → ℝ → ℝ
  logPi : Ω → ℝ → ℝ
  J : Ω → ℝ → ℝ
  H : Ω → ℝ → ℝ → ℝ
  g : Ω → ℝ → ℝ → ℝ
  terminal : Ω → ℝ → ℝ

namespace Windows
variable {Ω : Type*} (Q : Windows Ω)

def paid (a b L R : ℝ) (w : Ω) (u : ℝ) :=
  yieldAt a b L R (Q.T w) u (Q.Y w) (Q.logPi w) (Q.J w) (Q.terminal w u)
def spent (a C b l L D R : ℝ) (w : Ω) :=
  waste a C b l L D R (Q.T w) (Q.Y w) (Q.logPi w) (Q.J w)
def stop (n : ℕ) (w : Ω) := cutTime (Q.T w) (Q.B w) n
def centeredAt (a C b L R u : ℝ) (n : ℕ) (w : Ω) :=
  testIncrement a C b L R (Q.T w) u (Q.Y w) (Q.logPi w) (Q.J w) (Q.H w u) (Q.g w u)
    (Q.stop n w)

def regularAt (a C b L R u : ℝ) (w : Ω) :=
  gate L (Q.T w) R (Q.Y w) (Q.logPi w) u →
  ∀ n, IntegrableOn (productDrift a C b u (u-L) (Q.J w) (Q.H w u) (Q.g w u))
    (Ioc (u-L) (min u (Q.stop n w)))

def localAt (a C b l L D R u : ℝ) (w : Ω) :=
  0 ≤ Q.T w ∧ (∀ᶠ n : ℕ in atTop, Q.stop n w = Q.T w) ∧
    Eligible a C b l L D R (Q.T w) u (Q.Y w) (Q.logPi w) (Q.J w)
      (Q.H w u) (Q.g w u) (Q.terminal w u)

end Windows

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Windows Ω} {u : ℝ}

structure ProductInput (P : Measure Ω) (Q : Windows Ω) (a C b l L R : ℝ) : Prop where
  drift : ∀ᵐ u ∂days l L, ∀ᵐ w ∂P, Q.regularAt a C b L R u w
  balance : ∀ᵐ u ∂days l L, ∀ n, Centered P (Q.centeredAt a C b L R u n)

theorem product_floor [IsProbabilityMeasure P]
    (h₀ : 0 ≤ entryValue a C b L D R)
    (he : ∀ᵐ w ∂P, Q.localAt a C b l L D R u w)
    (hr : ∀ᵐ w ∂P, Q.regularAt a C b L R u w)
    (hc : ∀ n, Centered P (Q.centeredAt a C b L R u n))
    (hi : AEMeasurable (fun w => Q.paid a b L R w u) P)
    (hw : Integrable (fun w => Q.spent a C b l L D R w u) P) :
    entryValue a C b L D R ≤ (∫ w, Q.paid a b L R w u ∂P) +
      ∫ w, Q.spent a C b l L D R w u ∂P := by
  apply expected_floor h₀ hi hw hc
  filter_upwards [he,hr] with w hw hh
  obtain ⟨ht,hu,h⟩ := hw
  refine ⟨h.paid,h.nonnegative,fun n => h.bounded (cut_range ht n).2 (fun hy => hh hy n),?_⟩
  filter_upwards [hu] with n hn
  unfold Windows.centeredAt
  rw [hn]
  exact h.final_step (fun hg => by have hv := hh hg n; rw [hn] at hv; exact hv)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.product_floor

