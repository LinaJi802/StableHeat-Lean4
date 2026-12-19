import checks.NoiseExpansion

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
open Heat
variable {x t : ℝ}

lemma shrink_rate : HasDerivAt shrink (-(1/2:ℝ)) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).neg.div_const 2).exp
  unfold shrink
  simpa [neg_div] using h

lemma spread_rate : HasDerivAt spread 1 0 := by
  have h := (shrink_rate.pow 2).const_sub 1
  norm_num at h
  exact h

theorem ou_generator (hp : Smooth φ) (x : ℝ) :
    Tendsto (fun t => (ou t φ x - φ x)/t) (𝓝[>] 0) (𝓝 (Details.generator φ x)) := by
  have hs : HasDerivAt (fun t => φ (shrink t * x)) (deriv φ x * (-(1/2:ℝ)*x)) 0 := by
    have h := (hp.diff (shrink 0 * x)).hasDerivAt.comp 0 (shrink_rate.mul_const x)
    simpa only [comp_def,shrink_zero,one_mul] using h
  have h₁ := hs.tendsto_slope_zero_right
  have h₂ := spread_rate.tendsto_slope_zero_right
  simp only [zero_add,shrink_zero,one_mul,spread_zero,sub_zero,smul_eq_mul] at h₁ h₂
  have h := h₁.add (h₂.mul ((curvature_cont hp x).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))))
  rw [curvature_zero,one_mul,show deriv φ x * (-(1/2:ℝ)*x) + 1/2*lap φ x =
    Details.generator φ x by unfold Details.generator lap; ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [ou_expansion hp (le_of_lt (show 0 < t from ht))]
  ring

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.shrink_rate
#print axioms Manuscript.Sobolev.spread_rate
#print axioms Manuscript.Sobolev.ou_generator

