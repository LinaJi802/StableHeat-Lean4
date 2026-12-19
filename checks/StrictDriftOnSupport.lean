import checks.StrictCutoffDeficit

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Function
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}


variable {J n : ℕ}
local notation "p₀" => StableHeat.p

open Laplace (backward leftDrift leftState)

theorem gap_on_support (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hf : Data f)
    (hμ : 0 < SPDE.eval μ f) : 0 < SPDE.eval μ (fun y => (f y)^a-ψ a d (f y)) := by
  have hi := (hf.toBB.pow (zero_lt_one.trans ha.1).le hf.nn).integrable
    (μ := (μ : Measure ℝ))
  have hj := (Laplace.bb_ψ ha hd hf.toBB hf.nn).integrable (μ := (μ : Measure ℝ))
  have h := (integral_pos_iff_support_of_nonneg (f := f) hf.nn
    (hf.toBB.integrable (μ := (μ : Measure ℝ)))).mp hμ
  refine (integral_pos_iff_support_of_nonneg (f := fun y => (f y)^a-ψ a d (f y))
    (fun y => (ψ_bounds ha hd (hf.nn y)).2.1) (hi.sub hj)).mpr
      (h.trans_le (measure_mono ?_))
  intro y hy
  exact (sub_pos.mpr (strict_ψ ha hd (lt_of_le_of_ne (hf.nn y) (Ne.symm hy)))).ne'

/-- At any left state which charges the backward test, the cutoff drift is strictly negative. -/
theorem negative_left_drift (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hf : Data f)
    (hμ : 0 < SPDE.eval (leftState a d μ ω s) (backward a T f s)) :
    leftDrift a d μ (backward a T f) ω s < 0 := by
  have h : Data (backward a T f s) := hf.sol ha (T-s)
  have he := gap_on_support ha hd h hμ
  refine mul_neg_of_pos_of_neg (exp_pos _) ?_
  rw [← neg_pos,SPDE.eval,← integral_neg]
  simp only [neg_sub]
  exact he

end StableHeat.Cut

#print axioms StableHeat.Cut.gap_on_support
#print axioms StableHeat.Cut.negative_left_drift

