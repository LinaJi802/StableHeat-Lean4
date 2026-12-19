import StableHeat.Rates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! One-dimensional comparison lemmas used in the spectral and shooting arguments. -/
noncomputable section
namespace StableHeat
open Filter Topology Set Real

theorem inc_of_hasDeriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  obtain ⟨c, h₁, h₂⟩ := exists_deriv_eq_slope f hab hc
    (fun x hx => (h x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd,hp⟩ := h c h₁
  rw [hd.deriv] at h₂
  rw [h₂, le_div_iff₀ (sub_pos.mpr hab), zero_mul] at hp
  exact sub_nonneg.mp hp

theorem strictInc_of_hasDeriv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d x ∧ 0 < d) :
    f a < f b := by
  obtain ⟨c, h₁, h₂⟩ := exists_deriv_eq_slope f hab hc
    (fun x hx => (h x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd,hp⟩ := h c h₁
  rw [hd.deriv] at h₂
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (h₂ ▸ hp))

/-- At a minimum attained after the left endpoint one only needs left derivatives. -/
theorem min_deriv_nonpos {f : ℝ → ℝ} {a b x d : ℝ} (ha : a < x) (hb : x ≤ b)
    (h : ∀ y ∈ Icc a b, f x ≤ f y) (hd : HasDerivWithinAt f d (Icc a b) x) : d ≤ 0 := by
  by_contra! hp
  have tend := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have incl : 𝓝[<] x ≤ 𝓝[Icc a b \ {x}] x := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    refine mem_of_superset (Ioo_mem_nhdsLT ha) ?_
    intro y hy
    exact ⟨⟨hy.1.le,hy.2.le.trans hb⟩,hy.2.ne⟩
  obtain ⟨y,hy,hs⟩ := ((show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo a x from Ioo_mem_nhdsLT ha).and
    ((tend.mono_left incl).eventually (lt_mem_nhds hp))).exists
  rw [slope_def_field] at hs
  exact hs.not_ge (div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (h y ⟨hy.1.le,hy.2.le.trans hb⟩)) (sub_nonpos.mpr hy.2.le))

theorem second_deriv_nonpos {f v : ℝ → ℝ} {x d : ℝ}
    (h : ∀ y, f y ≤ f x) (hf : ∀ y, HasDerivAt f (v y) y)
    (hd : HasDerivAt v d x) : v x = 0 ∧ d ≤ 0 := by
  have h0 := (show IsLocalMax f x from Eventually.of_forall h).hasDerivAt_eq_zero (hf x)
  refine ⟨h0, ?_⟩
  by_contra! hp
  have incl : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono _ fun _ hy => (ne_of_gt hy)
  have he := (hd.tendsto_slope.mono_left incl).eventually (lt_mem_nhds hp)
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine (h b).not_gt (strictInc_of_hasDeriv hb
    (fun y _ => (hf y).continuousAt.continuousWithinAt) ?_)
  intro y hy
  have hsl : 0 < slope v x y := hsub hy
  rw [slope_def_field, h0, sub_zero] at hsl
  exact ⟨_, hf y, (div_pos_iff_of_pos_right (sub_pos.mpr hy.1)).mp hsl⟩

/-- The elementary form of the maximum principle needed here. -/
theorem positive_quadratic_tail_max {f : ℝ → ℝ} (hc : Continuous f)
    {A c : ℝ} (hpos : 0 < c) (bound : ∀ x, f x ≤ A - c * x^2) :
    ∃ x, ∀ y, f y ≤ f x := by
  let R := Real.sqrt ((A - f 0) / c)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have h0 : 0 ≤ A - f 0 := by simpa [sub_nonneg] using bound 0
  have eq : R^2 = (A - f 0)/c := Real.sq_sqrt (div_nonneg h0 hpos.le)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-R) R).Nonempty from ⟨0, neg_nonpos.mpr hR, hR⟩) hc.continuousOn
  refine ⟨x, fun y => ?_⟩
  by_cases hy : y ∈ Icc (-R) R
  · exact hmax hy
  have ha : R ≤ |y| := le_of_not_ge fun e => hy (abs_le.mp e)
  have hs := (sq_le_sq₀ hR (abs_nonneg y)).mpr ha
  rw [eq, sq_abs, div_le_iff₀ hpos] at hs
  exact (bound y).trans (le_trans (by linarith : A - c * y^2 ≤ f 0)
    (hmax (show 0 ∈ Icc (-R) R from ⟨neg_nonpos.mpr hR,hR⟩)))

/-- First contact above a level. -/
theorem first_cross {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (h0 : 0 < f a) (hb : f b ≤ 0) :
    ∃ z ∈ Ioc a b, f z = 0 ∧ ∀ x ∈ Ico a z, 0 < f x := by
  let S := Icc a b ∩ f ⁻¹' Iic 0
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn
    (show S.Nonempty from ⟨b,⟨hab.le,le_rfl⟩, hb⟩) continuousOn_id
  have hz0 : f z ≤ 0 := hz.2
  have hza : a < z := hz.1.1.lt_of_ne (by rintro rfl; exact h0.not_ge hz0)
  have hp (x) (hx : x ∈ Ico a z) : 0 < f x := by
    by_contra! h
    exact hx.2.not_ge (hmin (show x ∈ S from ⟨⟨hx.1, hx.2.le.trans hz.1.2⟩,h⟩))
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hza.le
    (hc.mono (Icc_subset_Icc_right hz.1.2)) (show (0:ℝ) ∈ Icc (f z) (f a) from ⟨hz0,h0.le⟩)
  have e : w = z := hw.2.eq_or_lt.resolve_right (fun h => (hp w ⟨hw.1,h⟩).ne' he)
  exact ⟨z,⟨hza,hz.1.2⟩,e ▸ he,hp⟩

end StableHeat
