import checks.ChargedMean

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Algebra of the bracketed averages. The Markov bound and the
exponential loss are added only once, even if the events overlap. -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q Q' : Windows Ω} {m : Ω → ℝ → ℝ} {u M : ℝ}
variable [IsProbabilityMeasure P]
variable {ρ σ : ℝ}

lemma discarded_slice (hb : 1 < b)
    (hw : ∀ᵐ w ∂P, Q.localAt a ρ b l L σ M u w)
    (hc : Budget P (fun w => Q.charged a b L M w u) (exp (M+C*price a b)))
    (hk : Integrable (fun w => Q.kept a b L M w u) P) :
    (∫ w, Q.paid a b L M w u ∂P) ≤ (∫ w, Q.kept a b L M w u ∂P) + tails a M C b := by
  have hd := hc.int.div_const b
  have hx := integrable_const (μ := P) ((b^2)⁻¹)
  refine (integral_mono_of_nonneg (hw.mono fun _ h => h.2.2.paid.1)
    ((hk.add hd).add hx) (hw.mono fun _ h => h.2.2.tails)).trans ?_
  rw [integral_add' (hk.add hd) hx,integral_add' hk hd,integral_div,
    integral_const,probReal_univ,one_smul,add_assoc,tails]
  exact add_le_add le_rfl (add_le_add (div_le_div_of_nonneg_right hc.le
    (zero_le_one.trans hb.le)) le_rfl)

theorem retained_mean (hl : 0 < l) (hL : 0 ≤ L) (hc : 0 ≤ C) (hb : 1 < b)
    (hg : ∀ᵐ w ∂P, Q.exhausts w ∧ Q.slows m l C w)
    (he : MomentInput P Q m l C L M)
    (hi : AEMeasurable (Function.uncurry (Q.charged a b L M)) (P.prod (days l L)))
    (hw : ∀ᵐ w ∂P, WideScreen Q a ρ b l L σ M w)
    (hk : AEMeasurable (Function.uncurry (Q.kept a b L M)) (P.prod (days l L))) :
    bracketMean P (Q.paid a b L M) l L ≤
      bracketMean P (Q.kept a b L M) l L + tails a M C b ∧
    bracketMean P (Q.kept a b L M) l L ≤ 1 := by
  have hr : ∀ᵐ w ∂P, ∀ᵐ u ∂days l L, Q.kept a b L M w u ∈ Icc 0 1 :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => retained_range _ _ _ _ _ _ _ _ _ _
  have hf := finite_joint hk hr
  have ht := zero_lt_one.trans hb
  have hh : 0 ≤ tails a M C b := by unfold tails; positivity
  have hn : 0 ≤ᵐ[days l L] fun u => ∫ w, Q.paid a b L M w u ∂P :=
    (days_in _ _).mono fun _ hu => integral_nonneg_of_ae
      (hw.mono fun _ h => (h _ hu).2.2.paid.1)
  refine ⟨?_,unit_mean hl hL hk hr⟩
  have hy := integrable_const (μ := days l L) (tails a M C b)
  have hx := integral_mono_of_nonneg hn (hf.integral_prod_right.add hy)
    (show _ ≤ᵐ[days l L] _ by
      filter_upwards [days_in _ _,he.slices hL hc hb hg hi,hf.prod_left_ae] with u hu hs hf'
      exact discarded_slice hb (hw.mono fun _ h => h _ hu) hs hf')
  rw [integral_add' hf.integral_prod_right hy,integral_const,smul_eq_mul] at hx
  rw [bracketMean,bracketMean,div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne',mul_comm (tails _ _ _ _)]
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (days_le hl.le hL) hh))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.discarded_slice
#print axioms StableHeat.Growth.Sampling.retained_mean

