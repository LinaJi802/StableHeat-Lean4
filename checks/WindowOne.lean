import checks.VarianceDrop
import checks.CutoffPaths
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
variable [IsProbabilityMeasure P]

variable {E : Set Ω} {g₀ : ℝ → ℝ} {w₀ : Ω} {b₀ : ℝ}
open HalfLine (supNorm supNorm_bound)
variable {Iₙ Jₙ : ℕ → ℝ → Ω → ℝ} {Wₙ : ℕ → Ω → ℝ}

def winTest (n : ℕ) := SPDE.cutoff ((n:ℝ)+1)

lemma win_valid (n) : SPDE.Test (winTest n) :=
  SPDE.cutoff_test (by positivity)

lemma win_bounds (n x) : winTest n x ∈ Icc (0:ℝ) 1 :=
  ⟨SPDE.cutoff_nn _ _,SPDE.cutoff_le _ _⟩

lemma win_norm (n) : supNorm (winTest n) = 1 := by
  have hh (x) : |winTest n x| ≤ 1 := by
    rw [abs_of_nonneg (win_bounds n x).1]
    exact (win_bounds n x).2
  apply le_antisymm (csSup_le (range_nonempty _) (forall_mem_range.mpr hh))
  have hi := supNorm_bound (win_valid n) 0
  rwa [show winTest n 0 = 1 from SPDE.cutoff_one (by positivity)
    (by rw [abs_zero]; positivity),abs_one] at hi

lemma win_eventual (x : ℝ) : ∀ᶠ n in atTop, winTest n x = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  exact SPDE.cutoff_one (by positivity) (hn.trans (le_add_of_nonneg_right zero_le_one))

def remainderField (R : Rain a P ℱ) (d : ℝ) (μ : SPDE.State) (n : ℕ) :=
  bare R d μ - missing a d (winTest n) (R.field d μ)

lemma remainder_known (R : Rain a P ℱ) (d μ n) : Known ℱ (remainderField R d μ n) := by
  have hi := bare_known R d μ
  have hj := missing_known a d (win_valid n).meas (R.field_pred d μ)
  unfold Known at hi hj
  exact hi.sub hj

omit [IsProbabilityMeasure P] in
lemma remainder_factor (R : Rain a P ℱ) (d μ n T) (w : Ω) (p : StableHeat.Mark) :
    segmentField (remainderField R d μ n) 0 T w p =
      (1 - winTest n p.2.1) * segmentField (bare R d μ) 0 T w p := by
  by_cases h : p.1 ∈ Ioc (0:ℝ) T
  · simp only [segmentField,h,ite_true,remainderField,Pi.sub_apply,bare,unweight_missing]
    ring
  simp [segmentField,h]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.win_valid
#print axioms Manuscript.Mesh.win_bounds
#print axioms Manuscript.Mesh.win_norm
#print axioms Manuscript.Mesh.win_eventual
#print axioms Manuscript.Mesh.remainder_known
#print axioms Manuscript.Mesh.remainder_factor

