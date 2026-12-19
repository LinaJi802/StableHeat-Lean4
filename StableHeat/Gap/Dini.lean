import StableHeat.Gap.Dissipate

/-! A one-sided differential inequality with the exact integrating factor. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


def Upper (f : ℝ → ℝ) (r d : ℝ) :=
  ∃ B : ℝ → ℝ, Tendsto B (𝓝[>] r) (𝓝 d) ∧
    ∀ᶠ t in 𝓝[>] r, (f t - f r)/(t-r) ≤ B t

lemma Upper.factor (hr : 0 < r) (h : Upper f r (-(d/r)*f r)) :
    Upper (fun t => t^d * f t) r 0 := by
  obtain ⟨B,hB,h⟩ := h
  have hd : HasDerivAt (fun x : ℝ => x^d) (d/r*r^d) r := by
    apply ((hasDerivAt_id' r).rpow_const (.inl hr.ne')).congr_deriv
    rw [rpow_sub hr,rpow_one]; ring
  have hs := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r)
  have ht := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi r))
  refine ⟨fun t => t^d * B t + _root_.slope (fun x : ℝ => x^d) r t * f r,?_,?_⟩
  · have e := (ht.mul hB).add (hs.mul_const (f r))
    rw [show r^d * (-(d/r)*f r) + d/r*r^d * f r = 0 by ring] at e
    exact e
  filter_upwards [h,self_mem_nhdsWithin] with t hb ht
  have hp := hr.trans (mem_Ioi.mp ht)
  rw [slope_def_field]
  exact le_trans (le_of_eq (by ring)) (add_le_add
    (mul_le_mul_of_nonneg_left hb (rpow_nonneg hp.le d)) (le_refl _))

lemma decay_of_upper (hs : 0 < s) (hst : s ≤ T) (hf : ContinuousOn f (Icc s T))
    (h : ∀ r ∈ Ico s T, Upper f r (-(d/r)*f r)) : T^d * f T ≤ s^d * f s := by
  let g (r : ℝ) := r^d * f r
  have hg : ContinuousOn g (Icc s T) := by
    apply ContinuousOn.mul _ hf
    exact fun r hb => ((continuousAt_id' r).rpow_const (.inl (hs.trans_le hb.1).ne')).continuousWithinAt
  refine image_le_of_liminf_slope_right_le_deriv_boundary hg
    (B := fun _ => g s) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hst)
  intro r hr ε hε
  obtain ⟨B,hB,he⟩ := (h r hr).factor (hs.trans_le hr.1)
  apply Eventually.frequently
  filter_upwards [he,hB.eventually (gt_mem_nhds hε)] with t ht ht'
  rw [slope_def_field]
  exact ht.trans_lt ht'

end StableHeat.Gap

