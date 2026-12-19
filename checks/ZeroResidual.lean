import checks.IntegralTimeline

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
variable {Z : SPDE.Path Ω}

lemma clipped_triangle {D : Type*} [MetricSpace D] (x y z : D) :
    min 1 (dist x z) ≤ min 1 (dist x y) + dist z y := by
  rcases le_total (1:ℝ) (dist x y) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
  rw [min_eq_right h,dist_comm z y]
  exact (min_le_right _ _).trans (dist_triangle _ _ _)

lemma clipped_int [IsFiniteMeasure P] {g : Ω → ℝ} (hm : Measurable g)
    (hg : ∀ w, g w ∈ Icc (0:ℝ) 1) : Integrable g P :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_of_nonneg (hg w).1).trans_le (hg w).2)

lemma zero_residual [IsFiniteMeasure P] {X G : Ω → Timeline T} (hx : Measurable X)
    (hg : Measurable G) {f : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (f n) P)
    (hb : ∀ n, ∀ᵐ w ∂P, min 1 (dist (X w) (G w)) ≤ f n w)
    (hl : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 0)) : X =ᵐ[P] G := by
  let u := fun w => min 1 (dist (X w) (G w))
  have hu : Integrable u P := clipped_int (measurable_const.min (hx.dist hg)) fun _ =>
    ⟨le_min zero_le_one dist_nonneg,min_le_left _ _⟩
  have hn : 0 ≤ᵐ[P] u := ae_of_all _ fun _ => le_min zero_le_one dist_nonneg
  have he : (∫ w, u w ∂P) = 0 :=
    le_antisymm (ge_of_tendsto hl (Eventually.of_forall fun n =>
      integral_mono_ae hu (hi n) (hb n))) (integral_nonneg_of_ae hn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hu).mp he] with w hw
  by_contra h
  exact (lt_min zero_lt_one (dist_pos.mpr h)).ne' hw

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.clipped_triangle
#print axioms Manuscript.Mesh.clipped_int
#print axioms Manuscript.Mesh.zero_residual

