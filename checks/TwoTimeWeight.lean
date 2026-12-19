import checks.PrimitiveProduct

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

open Manuscript.Details

lemma ratio_moving (hs : s ≤ T) (hh : h < 1) (x) :
    deriv (fun r => ratio T (r+h) x) s = deriv (fun r => ratio T (s+r) x) h := by
  unfold ratio
  rw [deriv_div_const,deriv_div_const,moving_derivatives hs hh]

lemma weight_bound (hs : s ∈ Icc (0:ℝ) T) (hh : h ∈ Ioo (0:ℝ) 1) (x) :
    ‖deriv (fun r => omega T (s+r) x) h‖ ≤ unitCap T * ψ x := by
  have hu := (ratio_slope hs hh x).2
  unfold ratio at hu
  rw [deriv_div_const,norm_div,Real.norm_eq_abs (ψ x),abs_of_pos (ψ_pos _)] at hu
  exact (div_le_iff₀ (ψ_pos _)).mp hu

lemma ratio_ac (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hh : h ∈ Ioo (0:ℝ) 1) (x) :
    AbsolutelyContinuousOnInterval (fun r => ratio T (r+h) x) s t := by
  have hv (r : ℝ) (hr : r ∈ uIcc s t) : r ∈ Icc (0:ℝ) T := by
    rw [uIcc_of_le hst] at hr
    exact ⟨hs.trans hr.1,hr.2.trans ht⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨unitCap T,(unitCap_pos T).le⟩)
  refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le (f := fun r => ratio T (r+h) x)
    (fun r hr => ?_) (fun r hr => ?_)
  · have hl := omega_slope (add_lt_add_of_le_of_lt (hv r hr).2 hh.2) x
    exact ((hl.comp r ((hasDerivAt_id' r).add_const h)).div_const _).differentiableAt
  · change ‖deriv (fun z => ratio T (z+h) x) r‖ ≤ unitCap T
    rw [ratio_moving (hv r hr).2 hh.2]
    exact (ratio_slope (hv r hr) hh x).2

end StableHeat.Physical

#print axioms StableHeat.Physical.ratio_moving
#print axioms StableHeat.Physical.weight_bound
#print axioms StableHeat.Physical.ratio_ac

