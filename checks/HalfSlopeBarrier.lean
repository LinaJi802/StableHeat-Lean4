import checks.FluxBySign

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

variable (P : StableHeat.Profile a)

lemma no_downward (ht : b < t) (hc : ContinuousOn f (Icc b t)) (h₀ : 0 ≤ f b)
    (hd : ∀ x ∈ Icc b t, f x = 0 → ∃ d, HasDerivAt f d x ∧ 0 < d) :
    0 < f t := by
  obtain ⟨y,hy,h₁⟩ : ∃ y ∈ Ico b t, 0 < f y := by
    rcases h₀.eq_or_lt with h|h
    · obtain ⟨d,hf,hp⟩ := hd b ⟨le_rfl,ht.le⟩ h.symm
      obtain ⟨y,hy,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ht)).and
        ((hasDerivAt_iff_tendsto_slope_left_right.mp hf).2.eventually (lt_mem_nhds hp))).exists
      rw [slope_def_field,← h,sub_zero] at he
      exact ⟨y,⟨hy.1.le,hy.2⟩,(div_pos_iff_of_pos_right (sub_pos.mpr hy.1)).mp he⟩
    exact ⟨b,⟨le_rfl,ht⟩,h⟩
  by_contra! hn
  obtain ⟨z,hz,he,hp⟩ := first_cross hy.2 (hc.mono (Icc_subset_Icc_left hy.1)) h₁ hn
  obtain ⟨d,hf,hg⟩ := hd z ⟨hy.1.trans hz.1.le,hz.2⟩ he
  refine hg.not_ge (min_deriv_nonpos hz.1 le_rfl (f := f) ?_ hf.hasDerivWithinAt)
  intro s hs
  rcases hs.2.eq_or_lt with h|h
  · exact le_of_eq (congrArg f h.symm)
  exact he.trans_le (hp _ ⟨hs.1,h⟩).le

lemma half_slope (ha : 19/10 < a) (h₀ : 5 ≤ P.U 10) (hx : 10 ≤ x) :
    x/2 ≤ P.U x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; linarith
  let f := fun t => P.U t-t/2
  have hd (t) : HasDerivAt f (deriv P.U t-1/2) t := by
    rw [(P.dU t).deriv]
    exact (P.dU t).sub ((hasDerivAt_id' t).div_const 2)
  have hi := no_downward h (f := f) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by unfold f; linarith only [h₀]) (fun t ht he =>
      ⟨_,hd t,sub_pos.mpr (barrier_speed P ha ht.1 (sub_eq_zero.mp he))⟩)
  exact (sub_pos.mp hi).le

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.no_downward
#print axioms Manuscript.Enclosure.half_slope
