import checks.JointGradient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat

lemma space_mean {f : ℝ → ℝ} (h : Differentiable ℝ f) (x y : ℝ) :
    ∃ z ∈ Icc (min x y) (max x y), f y - f x = deriv f z * (y - x) := by
  rcases lt_trichotomy x y with hx|hx|hx
  · obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hx h.continuous.continuousOn
      h.differentiableOn
    exact ⟨z,⟨(min_le_left _ _).trans hz.1.le,hz.2.le.trans (le_max_right _ _)⟩,
      ((eq_div_iff (sub_ne_zero.mpr hx.ne')).mp he).symm⟩
  · subst y
    exact ⟨x,⟨min_le_left _ _,le_max_left _ _⟩,by simp⟩
  · obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hx h.continuous.continuousOn
      h.differentiableOn
    refine ⟨z,⟨(min_le_right _ _).trans hz.1.le,hz.2.le.trans (le_max_left _ _)⟩,?_⟩
    linarith only [(eq_div_iff (sub_ne_zero.mpr hx.ne')).mp he]

/-- A two-coordinate chain rule. No joint time derivative is required. -/
theorem curve_rule {u : SpaceTime} {s y : ℝ → ℝ} {l ds dy dt : ℝ}
    (hs : HasDerivAt s ds l) (hy : HasDerivAt y dy l)
    (ht : HasDerivAt (fun t => u t (y l)) dt (s l))
    (hd : ∀ r, Differentiable ℝ (u (s r)))
    (hc : ContinuousAt (fun z : ℝ × ℝ => deriv (u z.1) z.2) (s l,y l)) :
    HasDerivAt (fun r => u (s r) (y r)) (dt*ds + deriv (u (s l)) (y l)*dy) l := by
  choose c h₁ h₂ using fun r => space_mean (hd r) (y l) (y r)
  have ty := hy.continuousAt.tendsto
  have tc : Tendsto c (𝓝 l) (𝓝 (y l)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := y l)).min ty)
      (by simpa using (tendsto_const_nhds (x := y l)).max ty)
      (fun r => (h₁ r).1) (fun r => (h₁ r).2)
  have td : Tendsto (fun r => deriv (u (s r)) (c r)) (𝓝[≠] l) (𝓝 (deriv (u (s l)) (y l))) :=
    (hc.tendsto.comp (hs.continuousAt.tendsto.prodMk_nhds tc)).mono_left nhdsWithin_le_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((ht.comp l hs).tendsto_slope.add (td.mul hy.tendsto_slope)).congr' ?_
  filter_upwards with r
  simp only [slope_def_field,comp_apply]
  rw [← mul_div_assoc,← h₂ r]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.curve_rule

