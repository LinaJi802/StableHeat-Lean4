import checks.WeightedTerminal

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}

lemma terminal_data (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T) (hg : Data g) :
    Data (B a (pulse a ε) g T) := by
  have H : Input a (pulse a ε) g := ⟨ha,(pulse_pos _ he).le,hg⟩
  exact ⟨H.B_trajectory.bb _ ht,fun y => (H.B_bounds ht y).1⟩

lemma terminal_identity (ht : 0 < T) (a ε g y) :
    termFactor a ε T * B a (pulse a ε) g T y =
      exp (-((y/√T)^2)/2) * wScaled a ε g T (y/√T) := by
  rw [at_terminal ht,mul_div_cancel₀ _ (sqrt_pos_of_pos ht).ne']

lemma terminal_integral (ht : 0 < T) (μ a ε x g) :
    terminal μ a ε T x g = obs μ x (fun y => termFactor a ε T * B a (pulse a ε) g T y) := by
  rw [obs_scale,terminal_eq ht]

lemma term_data (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T) (hg : Data g) :
    Data (fun y => termFactor a ε T * B a (pulse a ε) g T y) :=
  (terminal_data ha he ht hg).scale (termFactor_pos he ht).le

theorem Model.terminal_upper (M : Model a) (he : ε ∈ Ioc (0:ℝ) 1) (ht : ε ≤ T)
    (hg : Data g) (μ x) : terminal μ a ε T x g ∈ Icc 0 (M.edge * mass μ) := by
  have hp := he.1.trans_le ht
  have hd := term_data M.ha he.1 hp hg
  rw [terminal_integral hp]
  refine ⟨obs_nn _ _ hd,obs_sup μ x hd fun y => ?_⟩
  rw [terminal_identity hp]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (M.w_upper he ht hg _))
    (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  exact mul_le_of_le_one_right M.edge_pos.le
    (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y/√T)]))

end StableHeat.Mix

#print axioms StableHeat.Mix.terminal_identity
#print axioms StableHeat.Mix.Model.terminal_upper

