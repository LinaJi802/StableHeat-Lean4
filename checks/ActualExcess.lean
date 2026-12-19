import checks.SupremumCoefficient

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

/-- No parameters or hypotheses. In particular the failure is nonvacuous. -/
theorem actual_excess :
    let a := (3:ℝ)/2
    let d := (1:ℝ)/1000
    let μ := Cut.atom 0
    let R := Counting.toRain (Cloud.noise a)
    ∃ T ∈ Icc (1:ℝ) 2, ∃ φ : ℝ → ℝ, SPDE.Test φ ∧ (∀ x, 0 ≤ φ x) ∧ supNorm φ = 1 ∧
    ∃ I J : ℝ → Cloud.World → ℝ,
      IntegralOn R.toNoise (cutoff a d φ (R.field d μ)) T I ∧
      IntegralOn R.toNoise (tested a φ (R.field d μ)) T J ∧
      (∫ w, peak (I-J) T w ^ 2 ∂(Cloud.base a).completion) ∈ Ioc
        (errorConstant a * (supNorm φ)^2 * T * SPDE.mass μ * d^(2-a))
        (4 * errorConstant a * (supNorm φ)^2 * T * SPDE.mass μ * d^(2-a)) := by
  intro a d μ R
  have hμ : μ ≠ 0 := by
    have hh : (μ : Measure ℝ) univ = 1 := by
      change Measure.dirac (0:ℝ) univ = 1
      simp
    intro he
    rw [he] at hh
    exact zero_ne_one hh
  obtain ⟨T,ht,φ,hφ,hn,hb,I,J,hi,hj,_,_,hh⟩ := supremum_coefficient R
    (by constructor <;> norm_num [a]) (show 0 < d by norm_num [d]) hμ
  exact ⟨T,ht,φ,hφ,hn,hb,I,J,hi,hj,hh⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.actual_excess

