import checks.LikelihoodRate

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Pathwise first contact in (4.8), including both the mass exit and
the terminal horizon. R denotes the logarithm of the likelihood.
A downward jump cannot cause an overshoot at the upper boundary. -/

def contacts (B R : ℝ → ℝ) (t : ℝ) : Prop :=
  9*t ≤ B t ∨ t/4 ≤ R t

def triggers (l E : ℝ) (B R : ℝ → ℝ) : Set ℝ :=
  {t | t = E ∨ (l/2 ≤ t ∧ contacts B R t)}

def stopped (l E : ℝ) (B R : ℝ → ℝ) : ℝ :=
  sInf (triggers l E B R)

structure StartRule (l E : ℝ) (B R : ℝ → ℝ) : Prop where
  large : 0 < l
  bound : 0 ≤ E
  quiet : ∀ s ≤ l/2, B s = 0 ∧ R s = 0
  continuous : Continuous B
  right : ∀ s ∈ Ico (l/2) E, ContinuousWithinAt R (Ici s) s
  down : ∀ s ∈ Ioc (l/2) E, ∃ r, Tendsto R (𝓝[<] s) (𝓝 r) ∧ R s ≤ r

namespace StartRule
variable {B R : ℝ → ℝ} {E : ℝ} (H : StartRule l E B R)
include H

lemma least : IsLeast (triggers l E B R) (stopped l E B R) := by
  let S := triggers l E B R
  let u := stopped l E B R
  have hn : S.Nonempty := ⟨E,Or.inl rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro t (rfl|⟨hs,_⟩)
    · exact H.bound
    · exact (half_pos H.large).le.trans hs
  have hl : ∀ t ∈ S, u ≤ t := fun _ ht => csInf_le hb ht
  have ht : u ≤ E := hl E (Or.inl rfl)
  refine ⟨?_,fun x hx => hl x hx⟩
  rcases ht.eq_or_lt with he|he
  · exact Or.inl he
  have H₀ : l/2 ≤ u := by
    by_contra! hlt
    obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt hn (lt_min he hlt)
    rcases hx with hx|hx
    · exact (ne_of_lt (lt_min_iff.mp lt).1 hx).elim
    · exact (not_le.mpr (lt_min_iff.mp lt).2 hx.1).elim
  refine Or.inr ⟨H₀,?_⟩
  change 9*u ≤ B u ∨ u/4 ≤ R u
  by_contra! hn'
  have hm : ∀ᶠ x in 𝓝[≥] u, x < E ∧ B x < 9*x ∧ R x < x/4 := by
    have hh : ContinuousWithinAt (fun x : ℝ => 9*x) (Ici u) u := by fun_prop
    have hh' : ContinuousWithinAt (fun x : ℝ => x/4) (Ici u) u := by fun_prop
    exact (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds |>.and
      ((H.continuous.continuousWithinAt.tendsto.eventually_lt hh.tendsto hn'.1).and
        ((H.right _ ⟨H₀,he⟩).tendsto.eventually_lt hh'.tendsto hn'.2))
  obtain ⟨v,hv,hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hm
  obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt hn hv
  obtain ⟨hs,ha,hb'⟩ := hsub ⟨hl x hx,lt⟩
  rcases hx with hx|⟨_,hx|hx⟩
  · exact hs.ne hx
  · exact ha.not_ge hx
  exact hb'.not_ge hx

lemma before (ht : t ∈ Ico (l/2) (stopped l E B R)) :
    B t < 9*t ∧ R t < t/4 := by
  have hn : ¬ contacts B R t := fun hh =>
    ht.2.not_ge (H.least.2 (Or.inr ⟨ht.1,hh⟩))
  simpa only [contacts,not_or,not_le] using hn

lemma range : stopped l E B R ∈ Icc 0 E := by
  refine ⟨?_,H.least.2 (Or.inl rfl)⟩
  rcases H.least.1 with he|⟨he,_⟩
  · exact H.bound.trans_eq he.symm
  exact (half_pos H.large).le.trans he

lemma cap (ht : t ∈ Icc 0 (stopped l E B R)) :
    B t ≤ 9*t ∧ R t ≤ t/4 := by
  rcases le_or_gt t (l/2) with hs|hs
  · rw [(H.quiet t hs).1,(H.quiet t hs).2]
    exact ⟨mul_nonneg (by norm_num) ht.1,div_nonneg ht.1 (by norm_num)⟩
  have H₁ : ∀ᶠ s in 𝓝[<] t, B s ≤ 9*s ∧ R s ≤ s/4 := by
    filter_upwards [Ioo_mem_nhdsLT hs] with s hst
    have hc := H.before ⟨hst.1.le,hst.2.trans_le ht.2⟩
    exact ⟨hc.1.le,hc.2.le⟩
  have ht' : Tendsto id (𝓝[<] t) (𝓝 t) := nhdsWithin_le_nhds
  obtain ⟨q,hq,hr⟩ := H.down _ ⟨hs,ht.2.trans H.range.2⟩
  exact ⟨le_of_tendsto_of_tendsto
    (H.continuous.continuousWithinAt (s := Iio t) (x := t)).tendsto
    (ht'.const_mul 9) (H₁.mono fun _ hv => hv.1),
    hr.trans (le_of_tendsto_of_tendsto hq (ht'.div_const 4) (H₁.mono fun _ hv => hv.2))⟩

theorem contact (he : stopped l E B R < E) :
    let τ := stopped l E B R
    l/2 < τ ∧ (B τ = 9*τ ∨ R τ = τ/4) := by
  let τ := stopped l E B R
  have key := (H.least.1.resolve_left he.ne)
  have hd : l/2 < τ := by
    rcases key.1.eq_or_lt with eq|lt
    · obtain ⟨hb,hr⟩ := H.quiet _ eq.ge
      rcases key.2 with hu|hu <;> linarith only [hu,hb,hr,eq,H.large]
    exact lt
  have hu := H.cap (t := τ) ⟨H.range.1,le_rfl⟩
  exact ⟨hd,Or.imp hu.1.antisymm hu.2.antisymm key.2⟩

end StartRule

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.StartRule.least
#print axioms StableHeat.Growth.Sampling.StartRule.cap
#print axioms StableHeat.Growth.Sampling.StartRule.contact

