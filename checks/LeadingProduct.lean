import checks.ProjectionFactors

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

namespace Separated
variable (E : Separated ε T I)

theorem factor_error (M : Model a) (hR : 1 ≤ R) (μ : SPDE.State) :
    ∃ C > 0, ∀ {h l ε T : ℝ} {I : Window h l} (E : Separated ε T I)
      {f g : ℝ → ℝ} (_J : Local a R 1 h f) (K : Local a R 1 l g) (x : ℝ),
      |terminal μ a ε T x (fun y => f y+g y) -
        leftFactor M ε I.s f * E.rightFactor M μ x K.hg| ≤ C * I.scaleError a := by
  obtain ⟨A,hA,ha⟩ := splice_error M hR μ
  obtain ⟨B,hB,hb⟩ := middle_rank M R
  obtain ⟨D,hD,hd⟩ := profile_bound M
  have hq := mul_nonneg (SPDE.mass_nn μ) (smoothingC_nn a M.fee)
  refine ⟨A+SPDE.mass μ*smoothingC a M.fee*(B*D),by positivity,?_⟩
  intro h l ε T I E f g J K x
  have he := (E.spectral_product M μ x J.hg K.hg).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hb E J K) (hd ε E.he _ E.start f J.hg)
      (norm_nonneg _) (mul_nonneg hB.le (I.error_range M.ha).1.le)) hq)
  exact (abs_sub_le _ (E.splice M μ x J.hg K.hg) _).trans
    ((add_le_add (ha E J K x) he).trans_eq (by ring))

theorem product_bound (M : Model a) (μ : SPDE.State) :
    ∃ B > 0, ∀ {h l ε T : ℝ} {I : Window h l} (E : Separated ε T I)
      {f g : ℝ → ℝ}, Data f → ∀ (hg : Data g) (x : ℝ),
      |leftFactor M ε I.s f * E.rightFactor M μ x hg| ≤ B := by
  obtain ⟨D,hD,hd⟩ := profile_bound M
  have hq := mul_nonneg (SPDE.mass_nn μ) (smoothingC_nn a M.fee)
  refine ⟨1+D*(SPDE.mass μ*smoothingC a M.fee),by positivity,?_⟩
  intro h l ε T I E f g hf hg x
  have hl : |leftFactor M ε I.s f| ≤ D := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [unit_length M,one_mul]
    exact hd ε E.he _ E.start f hf
  rw [abs_mul]
  exact (mul_le_mul hl (E.right_factor_bound M μ x hg) (abs_nonneg _) hD.le).trans
    (le_add_of_nonneg_left one_pos.le)

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.factor_error
#print axioms StableHeat.Gap.Separated.product_bound

