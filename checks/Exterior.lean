import checks.ClassicalHeat
import checks.QuotientDrift

/-! Exterior comparison on an unbounded spatial region with continuous
defining function. The maximum is localized away from the boundary. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

open ClassicalHeat
variable {u : SpaceTime}

lemma curvature {y d : ℝ} (h : IsLocalMax f y)
    (hf : ∀ z, HasDerivAt f (g z) z) (hd : HasDerivAt g d y) : d ≤ 0 := by
  have h₀ := h.hasDerivAt_eq_zero (hf y)
  by_contra! hp
  have incl : 𝓝[>] y ≤ 𝓝[≠] y := nhdsWithin_mono _ fun _ hy => ne_of_gt hy
  have he := (hd.tendsto_slope.mono_left incl).eventually (lt_mem_nhds hp)
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨z,hz,hm⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and
    (h.filter_mono (nhdsWithin_le_nhds (s := Ioi y)))).exists
  refine hm.not_gt (strictInc_of_hasDeriv hz.1
    (fun r _ => (hf r).continuousAt.continuousWithinAt) ?_)
  intro w hw
  have hw' : 0 < _root_.slope g y w := hsub ⟨hw.1,hw.2.trans hz.2⟩
  rw [slope_def_field,h₀,sub_zero] at hw'
  exact ⟨_,hf w,(div_pos_iff_of_pos_right (sub_pos.mpr hw.1)).mp hw'⟩

lemma rect_ext {E : Set ℝ} (hc : IsCompact E)
    (hx : (t,x) ∈ Icc s t ×ˢ E)
    (hi : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ E)) :
    ∃ r ∈ Icc s t, ∃ y ∈ E, ∀ z ∈ Icc s t, ∀ w ∈ E, u z w ≤ u r y := by
  obtain ⟨⟨r,y⟩,⟨hr,hy⟩,hmax⟩ := (isCompact_Icc.prod hc).exists_isMaxOn ⟨_,hx⟩ hi
  exact ⟨r,hr,y,hy,fun z hz w hw => hmax (show (z,w) ∈ Icc s t ×ˢ E from ⟨hz,hw⟩)⟩

lemma exterior_contact (H : ClassicalHeat s u) (hu : UpperOnStrips s u)
    (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x → u s x ≤ 0)
    (hb : ∀ r ≥ s, ∀ y, f y = 0 → u r y ≤ 0)
    (ht : s ≤ t) (hx : 0 ≤ f x) (he : 0 < ε)
    (hg : 0 < u t x - ClassicalHeat.penalty s ε t x) :
    ∃ r ∈ Ioc s t, ∃ y, 0 < f y ∧ 0 < u r y ∧
      IsLocalMax (fun z => u r z - ClassicalHeat.penalty s ε r z) y ∧
      (∀ z ∈ Icc s t, u z y - ClassicalHeat.penalty s ε z y ≤ u r y - ClassicalHeat.penalty s ε r y) := by
  let v := fun r y => u r y - ClassicalHeat.penalty s ε r y
  obtain ⟨B,hB⟩ := hu _ ht
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop |x|).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop (B/ε)))).exists
  have hR₀ : 0 ≤ R := (abs_nonneg x).trans hR
  have hbR : B < ε*R^2 := (div_lt_iff₀' he).mp hr
  let E := Icc (-R) R ∩ f ⁻¹' Ici 0
  have hc : IsCompact E := isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
  have hi : ContinuousOn (Function.uncurry v) (Icc s t ×ˢ E) :=
    (H.sub (penaltyHeat s ε)).cont.mono (fun z hz => ⟨hz.1.1,trivial⟩)
  have hx' : (t,x) ∈ Icc s t ×ˢ E := ⟨right_mem_Icc.mpr ht,abs_le.mp hR,hx⟩
  obtain ⟨r,hr',y,hy,hmax⟩ := rect_ext hc hx' hi
  have hv : 0 < v r y := hg.trans_le (hmax t hx'.1 x hx'.2)
  have hn : 0 ≤ ClassicalHeat.penalty s ε r y := by
    exact mul_nonneg he.le (by linarith only [show s ≤ r from hr'.1,sq_nonneg y])
  have hp : 0 < u r y := hn.trans_lt (sub_pos.mp hv)
  have hym : 0 ≤ f y := hy.2
  have hs : s < r := hr'.1.lt_of_ne (fun e => hp.not_ge (e ▸ h₀ y hym))
  have hy' : 0 < f y := lt_of_le_of_ne hym (fun e => hp.not_ge (hb r hr'.1 y e.symm))
  refine ⟨r,⟨hs,hr'.2⟩,y,hy',hp,?_,fun z hz =>
    hmax z hz y hy⟩
  change ∀ᶠ z in 𝓝 y, v r z ≤ v r y
  filter_upwards [hf.continuousAt.eventually (le_mem_nhds hy')] with z hz
  by_cases h : z ∈ Icc (-R) R
  · exact hmax r hr' z ⟨h,hz⟩
  have ha : R ≤ |z| := le_of_not_ge fun e => h (abs_le.mp e)
  exact (sub_nonpos.mpr ((hB r hr' z).trans
    (tail_penalty he hr'.1 hbR hR₀ ha).le)).trans hv.le

theorem exterior (H : ClassicalHeat s u) (hu : UpperOnStrips s u)
    (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x → u s x ≤ 0)
    (hb : ∀ r ≥ s, ∀ y, f y = 0 → u r y ≤ 0)
    (hr : ∀ r > s, ∀ y, 0 < f y → 0 < u r y → H.residual r y ≤ 0)
    (ht : s ≤ t) (hx : 0 ≤ f x) : u t x ≤ 0 := by
  by_contra! h
  let ε := u t x / (2*(1+2*(t-s)+x^2))
  have hn : 0 < 1+2*(t-s)+x^2 := by linarith [sq_nonneg x]
  have he : 0 < ε := div_pos h (by positivity)
  have hg : 0 < u t x - ClassicalHeat.penalty s ε t x := by
    rw [show ClassicalHeat.penalty s ε t x = u t x / 2 by unfold ClassicalHeat.penalty ε; field_simp]
    linarith
  obtain ⟨r,h₁,y,h₂,h₃,hm,hg'⟩ := exterior_contact H hu hf h₀ hb ht hx he hg
  let k := H.sub (penaltyHeat s ε)
  have hxx : H.XX r y - ε*2 ≤ 0 := curvature hm (k.dx r h₁.1) (k.dxx r h₁.1 y)
  have hc : -(H.T r y - ε*2) ≤ 0 :=
    min_deriv_nonpos (f := fun z => -(u z y - ClassicalHeat.penalty s ε z y)) h₁.1 h₁.2
      (fun z hz => neg_le_neg (hg' _ hz)) (k.dt r h₁.1 y).neg.hasDerivWithinAt
  have hh := hr r h₁.1 y h₂ h₃
  unfold ClassicalHeat.residual at hh
  linarith only [he,hxx,hc,hh]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.exterior
