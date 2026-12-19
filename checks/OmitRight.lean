import checks.OmitLeft

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

namespace Separated
variable (E : Separated ε T I)

include E in
theorem start_change (M : Model a) (hf : Data f) (J : Local a R 1 l g) :
    ‖profileVector a ε I.s f - profileVector a ε I.s (fun y => f y+g y)‖ ≤
      a*I.scaleError a*‖profileVector a ε I.s f‖ := by
  have hh := early_norm M E.he E.start hf J
  rw [one_rpow,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (I.price_bounds M.ha E.he.1 E.hh).2.2.2.1 (zero_lt_one.trans M.ha.1).le) (norm_nonneg _))

theorem early_result (M : Model a) (μ x) (hf : Data f) (J : Local a R 1 l g) :
    |E.right M μ x J.hg (profileVector a ε I.t (fun y => f y+g y)) - E.splice M μ x hf J.hg| ≤
      (SPDE.mass μ*smoothingC a M.fee) *
        (exp M.fee*(a*I.scaleError a*‖profileVector a ε I.s f‖)) := by
  have he : E.middle M (hf.add J.hg) (profileVector a ε I.s (fun y => f y+g y)) =
      profileVector a ε I.t (fun y => f y+g y) :=
    canonical_action M E.he E.start I.st (hf.add J.hg)
  rw [splice,← he,abs_sub_comm,← Real.norm_eq_abs,← map_sub,← map_sub]
  refine ((E.right M μ x J.hg).le_of_opNorm_le (E.right_bound ..) _).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (SPDE.mass_nn _) (smoothingC_nn ..)))
  exact ((E.middle M (hf.add J.hg)).le_of_opNorm_le (E.middle_bound ..) _).trans
    (mul_le_mul_of_nonneg_left (E.start_change M hf J) (exp_pos _).le)

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.start_change
#print axioms StableHeat.Gap.Separated.early_result

