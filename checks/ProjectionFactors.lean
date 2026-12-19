import checks.MiddleRank

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

namespace Separated
variable (E : Separated ε T I)

def leftFactor (M : Model a) (ε s : ℝ) (f : ℝ → ℝ) :=
  inner ℝ (groundVector M.toFrame) (profileVector a ε s f)

def rightFactor (M : Model a) (μ : SPDE.State) (x : ℝ) (hg : Data g) :=
  E.right M μ x hg (groundVector M.toFrame)

lemma factored (M : Model a) (μ x) (f : ℝ → ℝ) (hg : Data g) :
    E.right M μ x hg (projector M.toFrame (profileVector a ε I.s f)) =
      leftFactor M ε I.s f * E.rightFactor M μ x hg := by
  rw [projector,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,map_smul,smul_eq_mul]
  rfl

lemma spectral_product (M : Model a) (μ x) (hf : Data f) (hg : Data g) :
    |E.splice M μ x hf hg - leftFactor M ε I.s f * E.rightFactor M μ x hg| ≤
      (SPDE.mass μ*smoothingC a M.fee) *
        (‖E.middle M (hf.add hg) - projector M.toFrame‖ * ‖profileVector a ε I.s f‖) := by
  rw [← E.factored M μ x f hg,splice,← Real.norm_eq_abs,← map_sub]
  exact ((E.right M μ x hg).le_of_opNorm_le (E.right_bound ..) _).trans
    (mul_le_mul_of_nonneg_left
      ((E.middle M (hf.add hg) - projector M.toFrame).le_opNorm _)
      (mul_nonneg (SPDE.mass_nn _) (smoothingC_nn ..)))

lemma unit_length (M : Model a) : ‖groundVector M.toFrame‖ = 1 := by
  have h := (norm_ae (ground_ae M.toFrame)).trans M.G.unit_norm
  nlinarith [norm_nonneg (groundVector M.toFrame)]

lemma right_factor_bound (M : Model a) (μ x) (hg : Data g) :
    |E.rightFactor M μ x hg| ≤ SPDE.mass μ*smoothingC a M.fee := by
  have hh := (E.right M μ x hg).le_of_opNorm_le (E.right_bound ..) (groundVector M.toFrame)
  rwa [unit_length M,mul_one,Real.norm_eq_abs] at hh

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.factored
#print axioms StableHeat.Gap.Separated.spectral_product
#print axioms StableHeat.Gap.Separated.unit_length
#print axioms StableHeat.Gap.Separated.right_factor_bound

