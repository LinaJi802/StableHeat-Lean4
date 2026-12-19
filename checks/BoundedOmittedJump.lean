import checks.StrictNoiseJumps
import checks.ClockBarrierLemma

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

theorem bare_jump_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I) :
    ∀ᵐ w ∂P, ∀ t ∈ Ioc (0:ℝ) 1,
      |I t w - Function.leftLim (fun r => I (max r 0) w) t| ≤ d := by
  filter_upwards [bare_jumps ha hd hi (by norm_num),R.toNoise.simple_marks,
    upwards ha hd hμ hi (by norm_num),hi.cadlag] with w hj hm hp hc t ht
  have ht' : t ∈ Ioo (0:ℝ) 3 := ⟨ht.1,ht.2.trans_lt (by norm_num)⟩
  have hx := unclipped (W := fun r => I r w) hc ht.1
  rw [max_eq_left ht.1.le] at hx
  rw [abs_of_nonneg (hp t ht' _ hx).1,hj t ht' _ hx]
  change SimpleMarks (R.N w) at hm
  by_cases h : ∀ p : StableHeat.Mark, p.1 = t → R.N w {p} = 0
  · rw [Measure.restrict_eq_zero.mpr (hm.empty h),integral_zero_measure]
    exact hd.le
  push Not at h
  obtain ⟨p,rfl,hp'⟩ := h
  rw [hm.level_eq hp',integral_dirac,bare,unweight_missing,one_mul]
  exact min_le_right _ _

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.bare_jump_bound

