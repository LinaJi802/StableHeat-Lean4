import checks.OmitRight

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

namespace Separated
variable (E : Separated ε T I)

theorem splice_error (M : Model a) (hR : 1 ≤ R) (μ : SPDE.State) :
    ∃ C > 0, ∀ {h l ε T : ℝ} {I : Window h l} (E : Separated ε T I)
      {f g : ℝ → ℝ} (J : Local a R 1 h f) (K : Local a R 1 l g) (x : ℝ),
      |terminal μ a ε T x (fun y => f y+g y) - E.splice M μ x J.hg K.hg| ≤
        C * I.scaleError a := by
  obtain ⟨B,hB,hb⟩ := profile_bound M
  let A := SPDE.mass μ*smoothingC a M.fee
  have hA : 0 ≤ A := mul_nonneg (SPDE.mass_nn _) (smoothingC_nn ..)
  have hL := lateError_pos M hR
  have ha := zero_lt_one.trans M.ha.1
  refine ⟨1+(lateError M R*A*B + A*(exp M.fee*(a*B))),by positivity,?_⟩
  intro h l ε T I E f g J K x
  have hp := (I.error_range M.ha).1
  have hv := hb ε E.he _ E.finish _ (J.hg.add K.hg)
  have hs := hb ε E.he _ E.start _ J.hg
  have h₁ := E.right_change M μ x J K.hg (profileVector a ε I.t (fun y => f y+g y))
  have h₂ := E.early_result M μ x J.hg K
  rw [← show terminal μ a ε T x (fun y => f y+g y) =
    E.right M μ x (J.hg.add K.hg) (profileVector a ε I.t (fun y => f y+g y))
      from (normalized_observation M E.he E.finish E.room (J.hg.add K.hg) μ x).symm] at h₁
  have hl := h₁.trans (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (mul_nonneg hL.le hp.le) hA))
  have hr := h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (mul_nonneg ha.le hp.le)) (exp_pos _).le) hA)
  refine (abs_sub_le _ _ _).trans ((add_le_add hl hr).trans ?_)
  dsimp only [A] at *
  linarith only [hp]

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.splice_error

