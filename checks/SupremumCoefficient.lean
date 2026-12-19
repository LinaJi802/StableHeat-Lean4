import checks.StrictWindowExcess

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

/-- Strict failure of the printed coefficient in the maximal estimate immediately
following the exact identity. The upper endpoint here uses the L² Doob constant. -/
theorem supremum_coefficient (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (hμ : μ ≠ 0) :
    ∃ T ∈ Icc (1:ℝ) 2, ∃ φ : ℝ → ℝ, SPDE.Test φ ∧ (∀ x, 0 ≤ φ x) ∧ supNorm φ = 1 ∧
    ∃ I J : ℝ → Ω → ℝ,
      IntegralOn R.toNoise (cutoff a d φ (R.field d μ)) T I ∧
      IntegralOn R.toNoise (tested a φ (R.field d μ)) T J ∧
      (∀ᵐ w ∂P, ∀ t ≥ 0, eval (R.path d μ t w) φ = eval μ φ +
        (1/2:ℝ) * (∫ r in Ioc (0:ℝ) t, eval (R.path d μ r w) (deriv (deriv φ))) + I t w) ∧
      Integrable (fun w => peak (I-J) T w ^ 2) P ∧
      (∫ w, peak (I-J) T w ^ 2 ∂P) ∈ Ioc
        (errorConstant a * (supNorm φ)^2 * T * SPDE.mass μ * d^(2-a))
        (4 * errorConstant a * (supNorm φ)^2 * T * SPDE.mass μ * d^(2-a)) := by
  obtain ⟨T,ht,n,hh⟩ := strict_window_excess R ha hd hμ
  obtain ⟨I,J,_,hi,hj,_,hw,hb,_⟩ := cutoff_paths R ha hd μ
    (zero_le_one.trans ht.1) (win_valid n)
  exact ⟨T,ht,winTest n,win_valid n,fun x => (win_bounds n x).1,win_norm n,
    I,J,hi,hj,hw,hb.int,hh _ _ hi hj,hb.le⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.supremum_coefficient

