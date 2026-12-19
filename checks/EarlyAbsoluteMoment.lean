import checks.RareAbsolute
import checks.ShortWindow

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

theorem early_absolute : 3/10 * sigma a d T μ ≤ ∫ w, |I (earlyTime T) w| ∂P := by
  have he := early_mem H
  have hx := abs_rise_lower H.range hd H.initial hi le_rfl he.1.le he.2.le H.time.2
    (show 8*d ≤ 2/3*sigma a d T μ by linarith only [hd,hsmall])
    (variance_margin H hd).1 (MeasurableSet.univ (α := Ω))
  rw [probReal_univ,univ_inter,setIntegral_univ] at hx
  have hz := sigma_pos H hd
  have hp := (downside_risk R H.range hd H.initial H.time.1.le).trans H.small
  have hu : (∫ w, |I (earlyTime T) w - I 0 w| ∂P) = ∫ w, |I (earlyTime T) w| ∂P := by
    apply integral_congr_ae
    filter_upwards [bare_null H.range hd hi (by norm_num)] with w hw
    rw [hw,sub_zero]
  rw [hu] at hx
  linarith only [hx,hz,mul_le_mul_of_nonneg_left hp hz.le]

lemma retained_absolute :
    9/32 * sigma a d T μ ≤ (∫ w, |I (earlyTime T) w| ∂P) -
      ∫ w in downside R d μ T, |I (earlyTime T) w| ∂P := by
  have he := early_mem H
  obtain ⟨h₁,h₂⟩ := bare_variance H.range hd hi
    (show earlyTime T ∈ Icc (0:ℝ) 3 from ⟨he.1.le,he.2.le.trans (H.time.2.trans (by norm_num))⟩)
  rw [early_variance H hd] at h₂
  have hx := early_absolute H hd hi hsmall
  have hz := sigma_pos H hd
  have hh := rare_cost hz h₁ (h₂.trans_le (by nlinarith only [sq_nonneg (sigma a d T μ)]))
    ((downside_risk R H.range hd H.initial H.time.1.le).trans H.small)
  linarith only [hx,hz,hh]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.early_absolute
#print axioms Manuscript.Mesh.retained_absolute

