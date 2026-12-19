import checks.JointSpaceSlope

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma between_value (hf : Differentiable ℝ f) (x y : ℝ) :
    ∃ z ∈ Icc (min x y) (max x y), f y - f x = deriv f z * (y-x) := by
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨z,⟨hz.1.le,hz.2.le⟩,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  · exact ⟨x,by simp,by simp⟩
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
  rw [min_eq_right h.le,max_eq_left h.le]
  refine ⟨z,⟨hz.1.le,hz.2.le⟩,?_⟩
  linarith only [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he]

theorem along_curve {U : ℝ → ℝ → ℝ} {q X : ℝ → ℝ}
    (hq : HasDerivAt q v t) (hx : HasDerivAt X w t)
    (hu : HasDerivAt (fun s => U s (X t)) c (q t))
    (hd : ∀ᶠ s in 𝓝 t, Differentiable ℝ (U (q s)))
    (hj : ContinuousAt (fun z : ℝ × ℝ => deriv (U z.1) z.2) (q t,X t)) :
    HasDerivAt (fun s => U (q s) (X s)) (c*v + deriv (U (q t)) (X t)*w) t := by
  have h (s : ℝ) : ∃ z ∈ Icc (min (X t) (X s)) (max (X t) (X s)),
      Differentiable ℝ (U (q s)) →
      U (q s) (X s) - U (q s) (X t) = deriv (U (q s)) z * (X s-X t) := by
    by_cases hh : Differentiable ℝ (U (q s))
    · obtain ⟨z,hz,he⟩ := between_value hh (X t) (X s)
      exact ⟨z,hz,fun _ => he⟩
    exact ⟨X t,⟨min_le_left _ _,le_max_left _ _⟩,fun hh' => (hh hh').elim⟩
  choose Z hz he using h
  have hc := hx.continuousAt.tendsto
  have hz' : Tendsto Z (𝓝 t) (𝓝 (X t)) := by
    have hl := tendsto_const_nhds (x := X t) |>.min hc
    have hr := tendsto_const_nhds (x := X t) |>.max hc
    rw [min_self] at hl
    rw [max_self] at hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
      (fun s => (hz s).1) (fun s => (hz s).2)
  have hh : Tendsto (fun s => deriv (U (q s)) (Z s)) (𝓝 t) (𝓝 (deriv (U (q t)) (X t))) :=
    hj.tendsto.comp (hq.continuousAt.tendsto.prodMk_nhds hz')
  have ht : HasDerivAt (fun s => U (q s) (X t)) (c*v) t := hu.comp t hq
  rw [hasDerivAt_iff_tendsto_slope] at ht hx ⊢
  refine (ht.add ((hh.mono_left nhdsWithin_le_nhds).mul hx)).congr' ?_
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with s hs
  simp only [slope_def_field]
  rw [← mul_div_assoc,← he s hs,← add_div]
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.between_value
#print axioms StableHeat.Growth.Sampling.along_curve

