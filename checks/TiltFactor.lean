import checks.TerminalMinor
import checks.LaplaceStrength

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

def damping (μ : State) (a ε T x : ℝ) (f : ℝ → ℝ) :=
  exp (-obs μ x (fun z => Y a (pulse a ε) f T z - Y a (pulse a ε) zero T z))

lemma damping_zero (μ a ε T x) : damping μ a ε T x zero = 1 := by
  simp [damping,obs,eval,center]

lemma damping_Z (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T)
    (hf : Data f) (μ x) :
    Z μ x (Y a (pulse a ε) f T) = damping μ a ε T x f * Z μ x (Y a (pulse a ε) zero T) := by
  have H : Input a (pulse a ε) f := ⟨ha,(pulse_pos _ he).le,hf⟩
  have H₀ : Input a (pulse a ε) zero := ⟨ha,(pulse_pos _ he).le,data_zero⟩
  rw [Z,damping,Z,obs_sub μ x (H.evolved ht) (H₀.evolved ht),← exp_add]
  congr 1
  ring

lemma amount_terminal (S : Solution N μ X w) (hd : DensityPoint P X w T x)
    (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T) (hf : Data f) (hc : Continuous f) :
    amount P a ε w X T x f =
      ε^ρ a (Lambda a) * amp (Lambda a) T *
        Z μ x (Y a (pulse a ε) zero T) * (damping μ a ε T x f * terminal μ a ε T x f) := by
  have hr : T^ρ a (Lambda a)*T^p a = T^(Lambda a+1/2) := by
    rw [← rpow_add ht]; congr 1; unfold ρ; ring
  have hn := rpow_pos_of_pos he (ρ a (Lambda a))
  have hp := rpow_pos_of_pos ht (ρ a (Lambda a))
  have ht' := rpow_pos_of_pos ht (p a)
  rw [tilt_by_derivative S hd ha hf hc he,damping_Z ha he ht hf,terminal_eq ht,termFactor,
    div_rpow ht.le he.le,amp,rpow_neg ht.le,← hr]
  field_simp

end StableHeat.Mix

#print axioms StableHeat.Mix.damping_zero
#print axioms StableHeat.Mix.damping_Z
#print axioms StableHeat.Mix.amount_terminal

