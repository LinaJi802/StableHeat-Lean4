import checks.SpectrumByEnergy
import checks.GaussianProfiles

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

theorem potential_C0 (ha : a ∈ Ioo (1:ℝ) 2) :
    (∀ x, 0 ≤ StableHeat.W a x) ∧ Continuous (StableHeat.W a) ∧
    Tendsto (StableHeat.W a) (cocompact ℝ) (𝓝 0) := by
  have h₀ := Sobolev.potential_pos ha
  refine ⟨fun x => (h₀ x).le,(Sobolev.potential_bound ha).continuous,?_⟩
  obtain ⟨C,hC,h⟩ := explicit_profile_upper ha (d:=3/8) (by constructor <;> norm_num)
  have he : Tendsto (fun x : ℝ => C * exp (-(3/8)*x^2)) (cocompact ℝ) (𝓝 0) := by
    have hh := ((tendsto_pow_atTop (n:=2) (α:=ℝ) (by decide)).comp
      (tendsto_norm_cocompact_atTop (E:=ℝ))).const_mul_atTop (by norm_num : (0:ℝ) < 3/8)
    simpa only [Function.comp_def,Real.norm_eq_abs,sq_abs,mul_zero,neg_mul] using
      (tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul C
  have hn (x) : 0 ≤ StableHeat.F a x := by
    rw [F_eq ha]
    exact ((Shooting.canonical a ha).pos _).le
  have hf := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he hn h
  have hp := sub_pos.mpr ha.1
  simpa only [zero_rpow hp.ne',mul_zero] using!
    (hf.rpow_const (.inr hp.le)).const_mul a

end Details

end Manuscript

#print axioms Manuscript.Details.potential_C0

