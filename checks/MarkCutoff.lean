import checks.SegmentEnergy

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

def missing (a d : ℝ) (φ : ℝ → ℝ) (u : SPDE.Density Ω) : Poisson.Field Ω :=
  fun w p => tested a φ u w p - cutoff a d φ u w p

lemma missing_known (a d) (hφ : Measurable φ) (hu : SPDE.Predictable ℱ u) :
    Known ℱ (missing a d φ u) := by
  let _ := predict ℱ
  have hi := linearField_known (amplitude_pred a hφ hu)
  have hj := cutoff_known a d hφ hu
  unfold Known at hi hj
  exact hi.sub hj

omit m in
lemma missing_exact (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (φ : ℝ → ℝ)
    (w : Ω) (hz : 0 ≤ Joint.panel u w z) :
    markSquare a (missing a d φ u) w z =
    ENNReal.ofReal (φ z.2 ^ 2 * (Joint.panel u w z * Cut.err a d)) := by
  have he (r : ℝ) : missing a d φ u w (z.1,z.2,r) ^ 2 =
      φ z.2 ^ 2 * (root a (Joint.panel u w z)*r-Cut.J a d (Joint.panel u w z) r)^2 := by
    simp only [missing,tested,amplitude,linearField,weightedRoot,cutRoot,
      cutoff,weightedJump,cutJump,Joint.panel,mul_assoc,← mul_sub,mul_pow]
  unfold markSquare
  simp_rw [he,ENNReal.ofReal_mul (sq_nonneg (φ z.2))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Cut.square_error ha hd hz]

omit m in
lemma missing_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hb : ∀ y, |φ y| ≤ c)
    (w : Ω) (hz : 0 ≤ Joint.panel u w z) :
    markSquare a (missing a d φ u) w z ≤
    ENNReal.ofReal ((Cut.err a d * c^2) * Joint.panel u w z) := by
  rw [missing_exact ha hd _ _ hz]
  refine ENNReal.ofReal_le_ofReal ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hb z.2) 2
  rw [sq_abs] at hh
  exact (mul_le_mul_of_nonneg_right hh (mul_nonneg hz (Cut.err_pos ha hd).le)).trans_eq
    (by ring)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.missing_known
#print axioms Manuscript.Mesh.missing_exact
#print axioms Manuscript.Mesh.missing_bound

