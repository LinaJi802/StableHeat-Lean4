import StableHeat.Joint.Skeleton

/-!
# Recovering the initial measure from the equation at time zero

For each smooth, compactly supported test the exceptional set can be
different. We use only countably many cutoffs of Gaussian kernels
to recover the measure up to a single null set.
-/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory Filter Topology SPDE Heat
open scoped ContDiff
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : FiniteMeasure ℝ}

theorem initial_ae {X : Ω → FiniteMeasure ℝ}
    (h : ∀ f, Test f → ∀ᵐ w ∂P, eval (X w) f = eval μ f) :
    ∀ᵐ w ∂P, X w = μ := by
  suffices he : ∀ᵐ w ∂P, ∀ n : ℕ, ∀ x : ℚ, M (mesh n) x (X w) = M (mesh n) x μ from
    he.mono fun _ hw => Joint.identify hw
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun x => ?_
  let f := fun k : ℕ => cutoff ((k:ℝ)+1) * heatTest (mesh n) x
  have hf (k : ℕ) : Test (f k) := by
    have hc := cutoff_test (R := (k:ℝ)+1) (by positivity)
    have hm : ContDiff ℝ ∞ (heatTest (mesh n) x) := by
      unfold heatTest K
      fun_prop
    exact ⟨hc.1.mul hm,hc.2.mul_right⟩
  have hl (ρ : State) : Tendsto (fun k => eval ρ (f k)) atTop (𝓝 (M (mesh n) x ρ)) := by
    obtain ⟨C,hC⟩ := (K_bb (mesh_pos n) x).bound
    refine eval_limit ρ (fun k => (hf k).meas) (B := C) (fun k y => ?_) (fun y => ?_)
    · rw [show f k y = _ * _ from Pi.mul_apply _ _ _,abs_mul,abs_of_nonneg (cutoff_nn _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le _ _)).trans (hC y)
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)]
        with k hk
      simp only [f,Pi.mul_apply,cutoff_one (R := (k:ℝ)+1) (by positivity)
        (show |y| ≤ (k:ℝ)+1 by linarith),one_mul]
  filter_upwards [ae_all_iff.mpr (fun k => h (f k) (hf k))] with w hw
  exact tendsto_nhds_unique_of_eventuallyEq (hl (X w)) (hl μ) (Eventually.of_forall hw)

end StableHeat.Statement
