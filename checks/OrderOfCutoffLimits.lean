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

lemma mixed_vanishes (ha : a ∈ Ioo (1:ℝ) 2) :
    Tendsto (mixed a) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun d : ℝ => d^(2-a)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (sub_pos.mpr ha.2)
  simpa only [mul_zero,zero_mul] using!
    (h.const_mul (cAlpha a)).mul_const (1/(2-a)+1/(a-1))

def dividedGap (a x c d : ℝ) (j : ℕ) := (x^a - ψ a d x)/(c*grid j^p₀ a)

/-- The scalar exponent error after division by the initial mass scale.
This statement concerns the local exponent, without any lower bound on the path error. -/
theorem two_orders (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 < x) (hc : 0 < c) :
    (∀ j, Tendsto (fun d => dividedGap a x c d j) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ d > 0, Tendsto (dividedGap a x c d) atTop atTop := by
  constructor
  · intro j
    have ht : Tendsto (fun d => x^a - ψ a d x) (𝓝[>] 0) (𝓝 0) := by
      have he := (mixed_vanishes ha).const_mul (x^2)
      rw [mul_zero] at he
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with d hd
        exact (ψ_bounds ha hd hx.le).2.1
      filter_upwards [self_mem_nhdsWithin] with d hd
      exact (ψ_bounds ha hd hx.le).2.2
    simpa only [zero_div] using! ht.div_const (c*grid j^p₀ a)
  intro d hd
  have ht : Tendsto (fun j => c*grid j^p₀ a) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun j =>
      mul_pos hc (rpow_pos_of_pos (grid_pos j) _)⟩
    simpa only [mul_zero] using
      (Mix.grid_lim.rpow_const_nhds_zero (zero_lt_one.trans (one_lt_p ha))).const_mul c
  unfold dividedGap
  simpa only [div_eq_mul_inv,comp_def] using
    (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop (sub_pos.mpr (strict_ψ ha hd hx))

end StableHeat.Cut

#print axioms StableHeat.Cut.mixed_vanishes
#print axioms StableHeat.Cut.two_orders

