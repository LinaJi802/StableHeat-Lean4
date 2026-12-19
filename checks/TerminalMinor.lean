import checks.PairedTerminals

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

namespace Separated
variable (E : Separated ε T I)

theorem terminal_minor (M : Model a) (hR : 1 ≤ R) (μ : SPDE.State) :
    ∃ C > 0, ∀ {h l ε T : ℝ} {I : Window h l}, Separated ε T I →
      ∀ {f g : ℝ → ℝ}, Local a R 1 h f → Local a R 1 l g → ∀ x,
      |terminal μ a ε T x (fun y => f y+g y)*terminal μ a ε T x zero -
       terminal μ a ε T x f * terminal μ a ε T x g| ≤ C*(h/l)^(2*omega a) := by
  obtain ⟨A,hA,ha⟩ := pair_error M hR μ
  refine ⟨2*A,by positivity,?_⟩
  intro h l ε T I E f g J K x
  have J₀ := Local.none a hR I.hh
  have K₀ := Local.none a hR I.hl
  have h₁ := ha E J K J₀ K₀ x
  have h₂ := ha E J K₀ J₀ K x
  have hc := show
      (leftFactor M ε I.s f * E.rightFactor M μ x K₀.hg) *
        (leftFactor M ε I.s zero * E.rightFactor M μ x K.hg) =
      (leftFactor M ε I.s f * E.rightFactor M μ x K.hg) *
        (leftFactor M ε I.s zero * E.rightFactor M μ x K₀.hg) by ring
  rw [hc] at h₂
  simp only [Mix.zero,zero_add,add_zero] at h₁ h₂
  rw [← (I.error_forms a).2,two_mul,add_mul]
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.terminal_minor

