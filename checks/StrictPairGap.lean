import checks.PairMaximumLower

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]
variable (H : ShortWindow a μ T) (hd : 0 < d)
  (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
  (hsmall : 240 * d ≤ sigma a d T μ)
include H hd hi hsmall

/-- Uniform two-time gain before replacing the constant test by a compact one. -/
theorem pair_gap :
    (2003/2000) * sigma a d T μ ^ 2 ≤
      ∫ w, max (I (earlyTime T) w ^ 2) (I T w ^ 2) ∂P := by
  have he := early_mem H
  have ht₃ := H.time.2.trans (by norm_num : (1:ℝ) ≤ 3)
  have h₀ : earlyTime T ∈ Icc (0:ℝ) 3 := ⟨he.1.le,he.2.le.trans ht₃⟩
  obtain ⟨hx,hx'⟩ := bare_variance H.range hd hi h₀
  rw [early_variance H hd] at hx'
  have hy := bare_lp H.range hd hi H.time.1.le H.time.2
  have ho := against_past H.range hd hi he.1.le he.2.le ht₃ MeasurableSet.univ hx
    (hi.adapted _ h₀)
  rw [setIntegral_univ] at ho
  refine le_trans ?_ (pair_max_lower hx hy ho)
  linarith only [absolute_interaction H hd hi hsmall,hx']

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.pair_gap

