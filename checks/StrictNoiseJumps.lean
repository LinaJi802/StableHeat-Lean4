import checks.StrictHeatSeed
import checks.UnweightedJumps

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

omit m [IsProbabilityMeasure P] in
lemma unweight_missing (a d : ℝ) (φ : ℝ → ℝ) (u : SPDE.Density Ω)
    (w : Ω) (p : StableHeat.Mark) :
    missing a d φ u w p = φ p.2.1 * min (root a (u p.1 w p.2.1) * p.2.2) d := by
  simp only [missing,tested,amplitude,linearField,weightedRoot,cutRoot,
    cutoff,weightedJump,cutJump,mul_assoc,← mul_sub,Cut.J_error]

theorem strict_marks (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hμ : μ ≠ 0) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂R.N w, 0 < bare R d μ w p := by
  filter_upwards [positive_flow R ha hd hμ,R.support] with w hw hp
  filter_upwards [hp] with p ht
  rw [bare,unweight_missing,one_mul]
  exact lt_min (mul_pos (rpow_pos_of_pos (hw _ ht.1 _) _) ht.2) hd

theorem upwards (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ t ∈ Ioo 0 T, ∀ v : ℝ, Across (fun r => I r w) t v →
      0 ≤ v ∧ (∀ p : StableHeat.Mark, p.1 = t → R.N w {p} ≠ 0 → 0 < v) := by
  filter_upwards [strict_marks R ha hd hμ,bare_jumps ha hd hi hT,
    R.toNoise.simple_marks] with w hw hj hs t ht v hv
  rw [hj t ht v hv]
  refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae (hw.mono fun _ h => h.le)),?_⟩
  rintro p rfl hp
  change 0 < ∫ q in Cloud.level p.1, bare R d μ w q ∂R.toNoise.N w
  rw [hs.level_eq hp,integral_dirac]
  by_contra hn
  apply hp
  exact measure_mono_null (singleton_subset_iff.mpr hn) hw

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.unweight_missing
#print axioms Manuscript.Mesh.strict_marks
#print axioms Manuscript.Mesh.upwards

