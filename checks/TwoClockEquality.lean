import checks.TwoClockFatou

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

theorem no_peak_saving (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I) (hT : T ∈ Icc 1 2)
    (hj : ∀ n, IntegralOn R.toNoise (missing a d (winTest n) (R.field d μ)) T (Jₙ n))
    (h : ∀ n, Budget P (fun w => peak (Jₙ n) T w ^ 2) (Cut.err a d * T * SPDE.mass μ)) :
    ∀ᵐ w ∂P, I 1 w ^ 2 ≤ I T w ^ 2 := by
  have ht : T ≤ 3 := hT.2.trans (by norm_num)
  have h₁ : (1:ℝ) ∈ Icc 0 T := ⟨zero_le_one,hT.1⟩
  have h₂ : T ∈ Icc 0 T := ⟨zero_le_one.trans hT.1,le_rfl⟩
  have hh := two_clock_fatou (I := I) (T := T) (Jₙ := Jₙ)
    (win_converges ha hd hi hj h₁ ht) (win_converges ha hd hi hj h₂ ht)
    (fun n => two_clock_bound (hj n) hT.1 (h n))
  obtain ⟨hx,hv⟩ := bare_variance ha hd hi (show T ∈ Icc 0 3 from ⟨h₂.1,ht⟩)
  have hl : (fun w => I T w ^ 2) ≤ᵐ[P] fun w => max (I 1 w ^ 2) (I T w ^ 2) :=
    ae_of_all _ fun _ => le_max_right _ _
  have he := (integral_eq_iff_of_ae_le hx.integrable_sq hh.int hl).mp
    ((integral_mono_ae hx.integrable_sq hh.int hl).antisymm (hh.le.trans_eq hv.symm))
  exact he.mono fun w hw => (le_max_left _ _).trans_eq hw.symm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.no_peak_saving

