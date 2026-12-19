import checks.RetainedMean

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


omit [IsProbabilityMeasure P] in
theorem mean_from_slices (hl : 0 < l) (hL : 0 ≤ L)
    (hs : ∀ᵐ u ∂days l L, Budget P (fun w => Q.charged a b L M w u) (exp (M+C*price a b))) :
    bracketMean P (Q.charged a b L M) l L ≤ exp (M+C*price a b) := by
  rw [bracketMean,div_le_iff₀ hl]
  have h₁ := integral_mono_of_nonneg (hs.mono fun _ h => integral_nonneg_of_ae h.nn)
    (integrable_const _) (hs.mono fun _ h => h.le)
  rw [integral_const,smul_eq_mul] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_right (days_le hl.le hL) (exp_pos _).le).trans_eq
    (mul_comm _ _))

theorem retained_by_slices (hl : 0 < l) (hL : 0 ≤ L) (hb : 1 < b)
    (hs : ∀ᵐ u ∂days l L, Budget P (fun w => Q.charged a b L M w u) (exp (M+C*price a b)))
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
      filter_upwards [days_in _ _,hs,hf.prod_left_ae] with u hu hs hf'
      exact discarded_slice hb (hw.mono fun _ h => h _ hu) hs hf')
  rw [integral_add' hf.integral_prod_right hy,integral_const,smul_eq_mul] at hx
  rw [bracketMean,bracketMean,div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne',mul_comm (tails _ _ _ _)]
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (days_le hl.le hL) hh))


def pricePower (a M C b : ℝ) := (M+C*price a b)/log b

theorem price_little_o (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (M C : ℝ) :
    Tendsto (pricePower a M C) atTop (𝓝 0) ∧
      ∀ b : ℝ, 1 < b → exp (M+C*price a b) = b ^ pricePower a M C b := by
  constructor
  · have h := (tendsto_log_atTop.const_div_atTop M).add ((price_growth ha hp).2.const_mul C)
    unfold pricePower
    simpa only [mul_zero,zero_add,add_div,mul_div_assoc] using h
  intro b hb
  rw [rpow_def_of_pos (zero_lt_one.trans hb),pricePower,mul_div_cancel₀ _ (log_pos hb).ne']

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.mean_from_slices
#print axioms StableHeat.Growth.Sampling.retained_by_slices
#print axioms StableHeat.Growth.Sampling.price_little_o

