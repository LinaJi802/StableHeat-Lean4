import checks.MehlerDecay
import StableHeat.Transform.Normalization

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}

def ell (μ : State) (T x : ℝ) (f : ℝ → ℝ) :=
  ∫ y, exp (-((y-x)/√T)^2/2) * f ((y-x)/√T) ∂(μ : Measure ℝ)

def terminal (μ : State) (a ε T x : ℝ) (g : ℝ → ℝ) :=
  ell μ T x (wScaled a ε g T)

def termFactor (a ε T : ℝ) := pulse a ε * T^p a * (T/ε)^ρ a (Lambda a)

lemma termFactor_pos (he : 0 < ε) (ht : 0 < T) : 0 < termFactor a ε T :=
  mul_pos (mul_pos (pulse_pos _ he) (rpow_pos_of_pos ht _))
    (rpow_pos_of_pos (div_pos ht he) _)

lemma at_terminal (ht : 0 < T) (a ε g z) :
    exp (-(z^2)/2) * wScaled a ε g T z = termFactor a ε T * B a (pulse a ε) g T (√T*z) := by
  unfold wScaled wz termFactor
  rw [neg_div,exp_neg]
  field_simp

theorem terminal_eq (ht : 0 < T) (μ a ε x g) :
    terminal μ a ε T x g = termFactor a ε T * obs μ x (B a (pulse a ε) g T) := by
  rw [terminal,ell,← obs_scale,obs,eval]
  apply integral_congr_ae
  filter_upwards with y
  rw [at_terminal ht,mul_div_cancel₀ _ (sqrt_pos_of_pos ht).ne']
  rfl

end StableHeat.Mix

#print axioms StableHeat.Mix.at_terminal
#print axioms StableHeat.Mix.terminal_eq

