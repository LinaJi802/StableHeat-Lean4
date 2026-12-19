import checks.UpperMehler

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

open Gap

theorem Model.uniform_propagator (M : Model a) :
    ∃ C > 0, ∀ ε (he : 0 < ε), ∀ s (hs : ε ≤ s), ∀ T (ht : s ≤ T),
      ∀ g (hg : Data g),
      ‖(model_flow M he hs ht hg).evolution‖ ≤ C ∧
      ∃ hm : MemLp (wScaled a ε g s) 2 Form.m, ‖hm.toLp _‖ ≤ C := by
  refine ⟨max (exp M.fee) (exp M.fee * Form.Z),lt_max_of_lt_left (exp_pos _),?_⟩
  intro ε he s hs T ht g hg
  obtain ⟨hm,hb⟩ := norm_from_operator M he hs hg
  exact ⟨(model_flow M he hs ht hg).op_norm.trans (le_max_left _ _),hm,
    hb.trans (le_max_right _ _)⟩

theorem Model.endpoints_by_projection (M : Model a) (R : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ ε > 0, ∀ t ≥ ε, ∀ z, |z| ≤ R →
      wScaled a ε zero t z ∈ Icc c C := by
  obtain ⟨c,hc,H⟩ := constant_floor M.toFrame R
  have hh := mul_pos Form.Z_pos (exp_pos (-(initialPrice a)))
  refine ⟨_,mul_pos hh hc,_,mul_pos (exp_pos (R^2/2)) (ceiling_pos M),?_⟩
  intro ε he t ht z hz
  obtain ⟨u,hu,heq,_⟩ := (ground_regime M.toFrame he ht).solve_nn (initial_one a he)
  refine ⟨(mul_le_mul_of_nonneg_left (H he ht hu heq z hz) hh.le).trans
    (normalized_dominates M.toFrame he ht hu heq z),?_⟩
  have hb := w_ceiling M he ht data_zero z
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hb
  apply (le_abs_self _).trans (hb.trans _)
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (ceiling_pos M).le
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (hz.trans (le_abs_self _))) (by norm_num)

end StableHeat.Mix

#print axioms StableHeat.Mix.Model.uniform_propagator
#print axioms StableHeat.Mix.Model.endpoints_by_projection

