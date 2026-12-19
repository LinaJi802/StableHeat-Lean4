import checks.IdentifyField
import StableHeat.SPDE.Cutoff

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

def radius (n : ℕ) : ℝ := 2^n
def window (n : ℕ) := SPDE.cutoff (radius n)

lemma radius_pos (n) : 0 < radius n := by unfold radius; positivity
lemma radius_top : Tendsto radius atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

lemma window_test (n) : SPDE.Test (window n) := SPDE.cutoff_test (radius_pos n)

lemma window_bounds (n x) : window n x ∈ Icc (0:ℝ) 1 :=
  ⟨SPDE.cutoff_nn _ _,SPDE.cutoff_le _ _⟩

lemma window_one (hx : |x| ≤ radius n) : window n x = 1 :=
  SPDE.cutoff_one (radius_pos n) hx

lemma window_zero (hx : radius (n+1) ≤ |x|) : window n x = 0 := by
  apply SPDE.bump.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (radius_pos _),le_div_iff₀ (radius_pos _)]
  change 2*radius n ≤ |x|
  rwa [show 2*radius n = radius (n+1) by unfold radius; ring]

lemma window_mono (x) : Monotone fun n => window n x := by
  apply monotone_nat_of_le_succ
  intro n
  rcases le_total |x| (radius (n+1)) with he|he
  · rw [window_one he]
    exact (window_bounds _ _).2
  rw [window_zero he]
  exact (window_bounds _ _).1

lemma window_eventually (x) : ∀ᶠ n in atTop, window n x = 1 :=
  (radius_top.eventually (eventually_ge_atTop |x|)).mono fun _ hx => window_one hx

lemma window_initial (μ : SPDE.State) :
    Tendsto (fun n => eval μ (window n)) atTop (𝓝 (SPDE.mass μ)) :=
  SPDE.cutoff_limit μ radius_top radius_pos

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.radius_top
#print axioms Manuscript.Mesh.window_test
#print axioms Manuscript.Mesh.window_one
#print axioms Manuscript.Mesh.window_zero
#print axioms Manuscript.Mesh.window_mono
#print axioms Manuscript.Mesh.window_eventually
#print axioms Manuscript.Mesh.window_initial

