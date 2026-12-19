import checks.Snapshot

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
variable {κ : ℕ → ℕ} {q : ℚ} {ψ : ℝ → ℝ} {g' : ℝ → ℝ}

lemma outside_support (h : SPDE.Slice φ) (n : ℕ) :
    (∫ x in (support (window n))ᶜ, φ x) ≤
      SPDE.total φ - SPDE.pair φ (window n) := by
  classical
  have hi := h.int.mul_bdd (window_test n).meas.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (window_bounds n x).1).trans_le
      (window_bounds n x).2)
  have hs := (measurableSet_support (window_test n).meas).compl
  rw [SPDE.total,SPDE.pair,← integral_sub h.int hi,← integral_indicator hs]
  refine integral_mono (h.int.indicator hs) (h.int.sub hi) fun x => ?_
  change (support (window n))ᶜ.indicator φ x ≤ φ x - φ x * window n x
  rw [indicator_apply]
  split
  next hx =>
    rw [notMem_support.mp hx,mul_zero,sub_zero]
  exact sub_nonneg.mpr (mul_le_of_le_one_right (h.nn _) (window_bounds _ _).2)

lemma outside_closed (h : SPDE.Slice φ) (n : ℕ) :
    ((snapshot φ : SPDE.State) : Measure ℝ).real (tsupport (window n))ᶜ ≤
      SPDE.total φ - SPDE.pair φ (window n) := by
  have hs := (measurableSet_support (window_test n).meas).compl
  exact (measureReal_mono (compl_subset_compl.mpr (subset_tsupport _))).trans
    ((snapshot_mass h _ hs).trans_le (outside_support h n))

lemma total_on_slice (h : SPDE.Slice φ) (hκ : StrictMono κ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hh : ∀ n, |c - SPDE.pair φ (window (κ n))| ≤ e n) : SPDE.total φ = c := by
  have hl := ((snapshot_window h).comp hκ.tendsto_atTop).const_sub c
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' hl.abs he hh) (abs_nonneg _)))).symm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.outside_support
#print axioms Manuscript.Mesh.outside_closed
#print axioms Manuscript.Mesh.total_on_slice

