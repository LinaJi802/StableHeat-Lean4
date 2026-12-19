import checks.DeviationEnvelope

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

namespace Separated
variable (E : Separated ε T I)

theorem integrated_price (M : Model a) (R) :
    ∃ C > 0, ∃ D > 0, ∀ {ε h l : ℝ} {f g : ℝ → ℝ} (I : Window h l),
      0 < ε → ε ≤ h → Local a R 1 h f → Local a R 1 l g →
      totalDeviation a ε (fun y => f y+g y) I.s I.t ≤
        C*(∫ r in I.s..I.t, middleDensity a ε h l r) ∧
      C*(∫ r in I.s..I.t, middleDensity a ε h l r) ≤ D*I.scaleError a := by
  obtain ⟨C,hC,hc⟩ := local_integral M R
  have hd := (theta_range M.ha).1
  refine ⟨C,hC,C*(2/θ a+1),by positivity,?_⟩
  intro ε h l f g I he hh J K
  exact ⟨hc he hh J K I.spos I.st,
    (mul_le_mul_of_nonneg_left (I.middle_bound M.ha he hh) hC.le).trans_eq (mul_assoc ..).symm⟩

theorem middle_rank (M : Model a) (R) :
    ∃ C > 0, ∀ {h l ε T : ℝ} {I : Window h l} (E : Separated ε T I)
      {f g : ℝ → ℝ} (J : Local a R 1 h f) (K : Local a R 1 l g),
      ‖E.middle M (J.hg.add K.hg) - projector M.toFrame‖ ≤ C*I.scaleError a := by
  obtain ⟨_,_,D,hD,hd⟩ := integrated_price M R
  refine ⟨1+D*exp D,by positivity,?_⟩
  intro h l ε T I E f g J K
  have hp := hd I E.he.1 E.hh J K
  have hh := hp.1.trans hp.2
  have hc := I.error_range M.ha
  have hu := hh.trans (mul_le_of_le_one_right hD.le hc.2)
  have hr := rank_one_integral M E.he.1 E.start I.st (J.hg.add K.hg) (J.decays.add K.decays)
  refine hr.trans ((add_le_add (I.error_decays M.ha).2.2
    (mul_le_mul hh (exp_le_exp.mpr hu) (exp_pos _).le
      (mul_nonneg hD.le hc.1.le))).trans_eq ?_)
  ring

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.integrated_price
#print axioms StableHeat.Gap.Separated.middle_rank

