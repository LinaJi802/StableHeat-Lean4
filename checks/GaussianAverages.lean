import StableHeat.Both.Measurable
import checks.DensityTimes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}

lemma bar_integral (hf : Measurable f) : (∫ z, f z ∂Form.m) = Both.bar f := by
  have hi : Heat.P 1 f 0 = (∫ z, f z ∂Form.m) := by simp [Heat.P]
  rw [← hi,← av_heat hf zero_lt_one,av,Both.bar]
  rw [show heatTest 1 0 = K 1 by ext s; simp [heatTest]]

lemma bar_at_state (hf : Represents μ f) (a) (hh : 0 < h) (x) :
    (∫ z, rescale a h x f z ∂Form.m) = h^(-γ a) * M h x μ := by
  rw [bar_integral (rescaled_slice a hh x hf.slice).meas,Both.bar,
    Both.average a hh,one_mul,rpow_neg hh.le,div_eq_inv_mul,av,M,hf.eval]

lemma both_averages (hf : Represents μ f) (hg : Represents η g) (a) (hh : 0 < h) (x) :
    Both.sum (rescale a h x f) (rescale a h x g) = h^(-γ a)*(M h x μ + M h x η) ∧
    Both.difference (rescale a h x f) (rescale a h x g) = h^(-γ a)*(M h x μ - M h x η) := by
  simp only [Both.sum,Both.difference,← bar_integral (rescaled_slice a hh x hf.slice).meas,
    ← bar_integral (rescaled_slice a hh x hg.slice).meas,
    bar_at_state hf a hh,bar_at_state hg a hh,mul_add,mul_sub,and_self]

lemma keep_locations (hf : Represents μ f) (hg : Represents η g) (a) (hh : 0 < h) (x z) :
    let U := rescale a h x f
    let V := rescale a h x g
    Both.keep U V z ↔ |M h x μ - M h x η| < (M h x μ + M h x η)/2 ∨
      (M h x μ - M h x η)*(U z - V z) ≤ 0 := by
  obtain ⟨hs,hd⟩ := both_averages hf hg a hh x
  have hp := rpow_pos_of_pos hh (-γ a)
  dsimp only
  rw [Both.keep,hs,hd,abs_mul,abs_of_pos hp,mul_div_assoc,
    mul_lt_mul_iff_right₀ hp,mul_assoc]
  refine or_congr Iff.rfl ⟨fun ht => ?_,fun ht => mul_nonpos_of_nonneg_of_nonpos hp.le ht⟩
  exact (mul_le_mul_iff_right₀ hp).mp (by rw [mul_zero]; exact ht)

end Details

end Manuscript

#print axioms Manuscript.Details.bar_integral
#print axioms Manuscript.Details.bar_at_state
#print axioms Manuscript.Details.both_averages
#print axioms Manuscript.Details.keep_locations

