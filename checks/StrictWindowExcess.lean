import checks.TwoClockEquality

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable [IsProbabilityMeasure P]

variable {E : Set Ω} {g₀ : ℝ → ℝ} {w₀ : Ω} {b₀ : ℝ}
open HalfLine (supNorm supNorm_bound)
variable {Iₙ Jₙ : ℕ → ℝ → Ω → ℝ} {Wₙ : ℕ → Ω → ℝ}

theorem strict_window_excess (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (hμ : μ ≠ 0) :
    ∃ T ∈ Icc (1:ℝ) 2, ∃ n, ∀ I J : ℝ → Ω → ℝ,
      IntegralOn R.toNoise (cutoff a d (winTest n) (R.field d μ)) T I →
      IntegralOn R.toNoise (tested a (winTest n) (R.field d μ)) T J →
      errorConstant a * (supNorm (winTest n))^2 * T * SPDE.mass μ * d^(2-a) <
        ∫ w, peak (I-J) T w ^ 2 ∂P := by
  obtain ⟨M,hm⟩ := bare_process R ha hd μ (show (0:ℝ) ≤ 3 by norm_num)
  by_contra! h
  apply variance_drop ha hd hμ hm
  intro T ht
  choose I J hi hj hb using h T ht
  have he (n : ℕ) : IntegralOn R.toNoise
      (missing a d (winTest n) (R.field d μ)) T (J n - I n) :=
    integral_subtract (hj n) (hi n) (fun _ _ => rfl)
  apply no_peak_saving ha hd hm ht he
  intro n
  have hc := sample_cutoff_bound R ha hd μ (zero_le_one.trans ht.1)
    (win_valid n).meas (supNorm_bound (win_valid n)) (hi n) (hj n)
  have hx : Budget P (fun w => peak (I n - J n) T w ^ 2)
      (Cut.err a d * T * SPDE.mass μ) := by
    refine ⟨hc.nn,hc.int,(hb n).trans_eq ?_⟩
    rw [exact_error_constant,win_norm]
    ring
  exact hx.transfer (ae_of_all _ fun w => congrArg (· ^ 2) (peak_sub_comm (I n) (J n) T w))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.strict_window_excess

