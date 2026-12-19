import checks.SeparatedEvolution

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

namespace Separated
variable (E : Separated ε T I)

def lateError (M : Model a) (R : ℝ) := M.lateFee R * exp (M.lateFee R)

lemma lateError_pos (M : Model a) (hR : 1 ≤ R) : 0 < lateError M R :=
  mul_pos (M.lateFee_pos hR) (exp_pos _)

theorem right_change (M : Model a) (μ x) (J : Local a R 1 h f)
    (hg : Data g) (U : GaussianSpace) :
    |E.right M μ x (J.hg.add hg) U - E.right M μ x hg U| ≤
      (lateError M R * I.scaleError a) * (SPDE.mass μ*smoothingC a M.fee)*‖U‖ := by
  let L := M.lateFee R
  have hl : 0 < L := M.lateFee_pos J.hR
  have hd := I.error_range M.ha
  have hc : 0 ≤ L*I.scaleError a := mul_nonneg hl.le hd.1.le
  have he : exp (L*I.scaleError a)-1 ≤ lateError M R * I.scaleError a :=
    (exponential_error _).trans ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_of_le_one_right hl.le hd.2)) hc).trans_eq
      (by unfold lateError; dsimp [L]; ring))
  have eq : (fun y => f y+g y) = fun y => g y+f y := by ext; ring
  have H : Input a (pulse a ε) g := ⟨M.ha,(pulse_pos _ E.he.1).le,hg⟩
  unfold right
  refine (observe_difference _ _ hc ?_ ?_ _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (mul_nonneg (SPDE.mass_nn _) (smoothingC_nn ..))) (norm_nonneg _))
  · rw [eq]
    exact (Cost.of_le fun r hr y => sub_nonneg.mp
      (rate_change H J (I.tpos.trans_le hr.1) y).1).mono hc
  · rw [eq]
    have hv := M.rate_cost E.he.1 E.hh hg J I.tpos (I.tl.trans E.hl)
    rw [one_rpow,mul_one] at hv
    exact hv.mono (mul_le_mul_of_nonneg_left (I.price_bounds M.ha E.he.1 E.hh).2.2.1 hl.le)

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.right_change

