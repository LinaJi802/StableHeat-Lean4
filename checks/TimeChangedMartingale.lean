import checks.TerminalWeight
import checks.JacobianClock
import checks.DensityClock
import Mathlib.Probability.Martingale.Basic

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

variable {h : ℝ}

def clockFiltration (ℱ : Filtration ℝ m) (hh : 0 < h) (ht : 0 ≤ t) :
    Filtration (Icc (0:ℝ) (spanTime h t)) m where
  seq i := ℱ (age h t i.val)
  mono' _ _ hij := ℱ.mono ((age_monotone hh ht).monotone hij)
  le' _ := ℱ.le _

lemma Process.setIntegral [IsFiniteMeasure Q] (hx : Process Q N T ρ X X₀ 0 J)
    (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hle : s ≤ t) (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, X s w ∂Q) = ∫ w in A, X t w ∂Q := by
  have h₁ := (hx.trace.weight hs).int.integrableOn (s := A)
  have h₂ := (hx.trace.weight ht).int.integrableOn (s := A)
  have he := hx.mean.law _ _ hs.1 hle ht.2 _ (indicator_weight Q hA)
  rw [value_event _ _ _ _ (ℱ.le _ _ hA)] at he
  simp only [move,integral_sub h₂ h₁,bill,Pi.zero_apply,mul_zero,integral_zero,sub_eq_zero] at he
  exact he.symm

theorem Process.martingale_clock [IsFiniteMeasure Q] (hx : Process Q N t ρ X X₀ 0 J)
    (hw : Wide a h) (ht : t ∈ Icc (1/2:ℝ) 1) :
    Martingale (fun i : Icc (0:ℝ) (spanTime h t) => X (age h t i.val))
      (clockFiltration ℱ hw.step.1 (le_trans (by norm_num) ht.1)) Q := by
  have he (i : Icc (0:ℝ) (spanTime h t)) := (hw.actual ht i.property).1
  have hi (i) := (hx.trace.weight (he i)).int
  constructor
  · intro i
    exact (hx.trace.read _ (he i)).stronglyMeasurable
  intro i j hij
  have hm := (age_monotone hw.step.1 (show 0 ≤ t by linarith [ht.1])).monotone
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le (age h t i.val)) (hi j)
    (fun _ _ _ => (hi i).integrableOn) (fun _ hA _ => hx.setIntegral (he i) (he j) (hm hij) hA)
    (hx.trace.read _ (he i)).aestronglyMeasurable).symm

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.clockFiltration
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.setIntegral
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.martingale_clock

