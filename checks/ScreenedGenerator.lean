import checks.GaussianScreen


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

open Manuscript.Sobolev
variable {φ : ℝ → ℝ}


lemma screen_move (hf : Smooth φ) (h : decaysTwo φ) (a : ℝ) :
    ∃ A : ℝ, ∀ n : ℕ, ∀ x, |move a (screen n * φ) x| ≤ A := by
  obtain ⟨B,hB,hb⟩ := hf.localization
  obtain ⟨C,hC⟩ := screen_linear hf h
  refine ⟨(B+C)/2+|p a| * B,fun n x => ?_⟩
  unfold move gen
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (hb n x).2 (hC n x))) (by norm_num)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb n x).1 (abs_nonneg _)

lemma screen_same (hf : Smooth φ) (a x : ℝ) :
    ∀ᶠ n : ℕ in atTop, move a (screen n * φ) x = move a φ x := by
  filter_upwards [hf.localized x,screen_flat x] with n hv hx
  change (screen n * φ) x = φ x ∧ deriv (deriv (screen n * φ)) x =
    deriv (deriv φ) x at hv
  rw [move,gen,hv.1,hv.2,deriv_mul ((screen_test n).smooth.diff x) (hf.diff x),
    hx.2,hx.1,zero_mul,one_mul,zero_add]
  rfl

lemma move_continuous (hf : Smooth φ) (a : ℝ) : Continuous (move a φ) := by
  have h₁ := hf.smooth.continuous
  have h₂ := hf.diff'.continuous
  have h₃ : Continuous (deriv (deriv φ)) := hf.lap_cont
  unfold move gen
  fun_prop

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.screen_move
#print axioms StableHeat.Growth.Sampling.screen_same
#print axioms StableHeat.Growth.Sampling.move_continuous

