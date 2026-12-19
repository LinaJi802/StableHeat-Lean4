import checks.FieldNull

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

lemma ordered_mass (S : Scene f g) (he : SPDE.total f = SPDE.total g) : f =ᵐ[volume] g := by
  have h0 : ∫ y, (f-g) y = 0 := by
    simp only [Pi.sub_apply,integral_sub S.high.int S.low.int]
    exact sub_eq_zero.mpr he
  have heq := (integral_eq_zero_iff_of_nonneg_ae
    (show 0 ≤ᵐ[volume] f-g from S.order.mono fun _ h => sub_nonneg.mpr h)
    (S.high.int.sub S.low.int)).mp h0
  exact heq.mono fun _ h => sub_eq_zero.mp h

theorem matching_marks (H : Twin N μ η X Y u u') (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ 1 → N.N w {p} ≠ 0 →
      Scene (u p.1 w) (u' p.1 w) ∧
      (mass (Paper.prior X w p.1) = mass (Paper.prior Y w p.1) →
        u p.1 w p.2.1 = u' p.1 w p.2.1) := by
  let S := {q : (ℝ × Ω) × ℝ | u' q.1.1 q.1.2 q.2 ≤ u q.1.1 q.1.2 q.2 ∧
      (mass (preState X q.1) ≠ mass (preState Y q.1) ∨
        u q.1.1 q.1.2 q.2 = u' q.1.1 q.1.2 q.2)}
  have hS : @MeasurableSet _ ((pred ℱ).prod inferInstance) S := by
    let _ := pred ℱ
    have hu : Measurable (fun q : (ℝ × Ω) × ℝ => u q.1.1 q.1.2 q.2) := H.high.predictable
    have hg : Measurable (fun q : (ℝ × Ω) × ℝ => u' q.1.1 q.1.2 q.2) := H.low.predictable
    exact (measurableSet_le hg hu).inter ((measurableSet_eq_fun
      (Twin.mass_meas.comp ((predictable_state H.high ha).comp measurable_fst))
      (Twin.mass_meas.comp ((predictable_state H.low ha).comp measurable_fst))).compl.union
      (measurableSet_eq_fun hu hg))
  have hw : ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ∀ᵐ y ∂volume, ((t,w),y) ∈ S := by
    filter_upwards [Measure.ae_ae_of_ae_prod (H.scene le_rfl le_rfl),
      pre_represents H.high zero_le_one,pre_represents H.low zero_le_one] with w hw hx hy
    filter_upwards [hw,hx,hy] with t ht he hf
    by_cases h : mass (preState X (t,w)) = mass (preState Y (t,w))
    · filter_upwards [ht.order,ordered_mass ht (he.total.trans (h.trans hf.total.symm))] with y h₁ h₂
      exact ⟨h₁,.inr h₂⟩
    exact ht.order.mono fun _ h₁ => ⟨h₁,.inl h⟩
  filter_upwards [fields_at_marks N hS hw,represents_at_marks H.high ha zero_le_one,
    represents_at_marks H.low ha zero_le_one,N.simple_marks,H.high.cadlag,H.low.cadlag]
    with w hw hx hy hn h₁ h₂ p ht hp
  obtain ⟨ho,hm⟩ := hw p ht hp
  refine ⟨⟨(hx _ ht hp).slice,(hy _ ht hp).slice,ho.mono fun _ h => h.1⟩,fun he => ?_⟩
  apply hm.2.resolve_left
  rw [not_not,pre_eq h₁ (hn.atom hp).1.1,pre_eq h₂ (hn.atom hp).1.1]
  exact he

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.ordered_mass
#print axioms StableHeat.Growth.Sampling.matching_marks

