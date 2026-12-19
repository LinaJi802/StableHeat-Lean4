import checks.TotalFromDerivative

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

namespace Spot
variable (H : Spot N μ X w ε T x)
include H

lemma terminal_pos : 0 < terminal μ a ε T x zero := by
  have ht := zero_lt_one.trans_le H.ht.1
  have h₀ := H.pos
  rw [total_terminal H.S H.hd H.ha H.he.1 ht] at h₀
  exact pos_of_mul_pos_right h₀ (mul_nonneg
    (mul_nonneg (rpow_nonneg H.he.1.le _) (amp_pos _ ht).le) (exp_pos _).le)

lemma ratio (hf : Data f) (hc : Continuous f) :
    amount P a ε w X T x f / total P a ε w T x =
      damping μ a ε T x f * terminal μ a ε T x f / terminal μ a ε T x zero := by
  have ht := zero_lt_one.trans_le H.ht.1
  rw [amount_terminal H.S H.hd H.ha H.he.1 ht hf hc,
    total_terminal H.S H.hd H.ha H.he.1 ht, mul_div_mul_left]
  exact (mul_pos (mul_pos (rpow_pos_of_pos H.he.1 _) (amp_pos _ ht)) (exp_pos _)).ne'

theorem normalized_covariance (hf : Data f) (hg : Data g) (hc : Continuous f) (hd : Continuous g) :
    let Z₁ := variableZ X T x f
    let Z₂ := variableZ X T x g
    let n := terminal μ a ε T x
    let d := damping μ a ε T x
    let j := fun y => f y+g y
    |covariance (biased P a ε w T x) Z₁ Z₂| =
      |d j * n j * n zero - d f * d g * n f * n g|/(n zero)^2 := by
  dsimp only
  rw [covariance,H.Z_product hf hg,H.Z_expect,H.Z_expect,
    show (fun y => g y + f y) = fun y => f y + g y by ext; ring,
    H.ratio (hf.add hg) (hc.add hd),H.ratio hf hc,H.ratio hg hd,← abs_of_nonneg
      (sq_nonneg (terminal μ a ε T x zero)),← abs_div]
  congr 1
  have hp := H.terminal_pos
  field_simp

end Spot

end StableHeat.Mix

#print axioms StableHeat.Mix.Spot.terminal_pos
#print axioms StableHeat.Mix.Spot.ratio
#print axioms StableHeat.Mix.Spot.normalized_covariance

