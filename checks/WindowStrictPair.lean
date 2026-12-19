import checks.WindowPairTransfer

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

/-- The same test and the same two times work for every small enough cutoff. -/
theorem compact_pair_gap {n : ℕ} (hn : CoversBoth n T μ)
    (hj : IntegralOn R.toNoise (missing a d (winTest n) (R.field d μ)) T J) :
    (1001/1000)*sigma a d T μ ^ 2 <
      ∫ w, max (J (earlyTime T) w ^ 2) (J T w ^ 2) ∂P := by
  have he := early_mem H
  have ht₃ := H.time.2.trans (by norm_num : (1:ℝ) ≤ 3)
  have hs : earlyTime T ∈ Icc (0:ℝ) T := ⟨he.1.le,he.2.le⟩
  have ht : T ∈ Icc (0:ℝ) T := ⟨H.time.1.le,le_rfl⟩
  have hx := bare_lp H.range hd hi he.1.le (he.2.le.trans H.time.2)
  have hy := bare_lp H.range hd hi H.time.1.le H.time.2
  have h₁ := uniform_window_error H.range hd hi hj hs ht₃
  have h₂ := uniform_window_error H.range hd hi hj ht ht₃
  refine window_transfer hx hy (window_lp H.range hd hi hj hs ht₃)
    (window_lp H.range hd hi hj ht ht₃) (h₁.add h₂) (sq_pos_of_pos (sigma_pos H hd))
    (pair_gap H hd hi hsmall) ?_
  rw [sigma_sq H hd,← mul_add]
  unfold CoversBoth at hn
  exact (mul_le_mul_of_nonneg_left hn (Cut.err_pos H.range hd).le).trans_eq (by ring)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.compact_pair_gap

