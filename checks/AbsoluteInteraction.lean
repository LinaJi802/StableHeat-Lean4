import checks.EarlyAbsoluteMoment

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

lemma absolute_interaction :
    1/250 * sigma a d T μ ^ 2 ≤
      ∫ w, |I (earlyTime T) w * (I T w - I (earlyTime T) w)| ∂P := by
  have he := early_mem H
  have hz := sigma_pos H hd
  have h₁ := bare_lp H.range hd hi he.1.le (he.2.le.trans H.time.2)
  have h₂ := bare_lp H.range hd hi H.time.1.le H.time.2
  have hx := abs_lp h₁
  have hy : MemLp (fun w => |I T w - I (earlyTime T) w|) 2 P := abs_lp (h₂.sub h₁)
  have hm : Measurable[ℱ (earlyTime T)] (fun w => |I (earlyTime T) w|) :=
    continuous_abs.measurable.comp (hi.adapted _ ⟨he.1.le,he.2.le.trans
      (H.time.2.trans (by norm_num))⟩)
  have hh := pay_exception hm (fun _ => abs_nonneg _) (hx.integrable (by norm_num))
    (downside_meas R H.range hd μ H.time.1.le) (hy.integrable (by norm_num))
    (hx.integrable_mul hy)
    (fun _ hE => abs_rise_lower H.range hd H.initial hi he.1.le he.2.le le_rfl H.time.2
      (show 8*d ≤ sigma a d T μ/30 by linarith only [hsmall]) (variance_margin H hd).2 hE)
  simp_rw [abs_mul]
  refine le_trans ?_ hh
  have hc := mul_le_mul_of_nonneg_left (retained_absolute H hd hi hsmall)
    (show 0 ≤ 8/17*(sigma a d T μ/30) by positivity)
  exact le_trans (by linarith only [sq_nonneg (sigma a d T μ)]) hc

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.absolute_interaction

