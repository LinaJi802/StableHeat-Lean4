import checks.EventMeasurable

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Averaging the discounted first moment and controlling the tail
contributions on each time slice. -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q Q' : Windows Ω} {m : Ω → ℝ → ℝ} {u M : ℝ}
variable [IsProbabilityMeasure P]

lemma days_le (hl : 0 ≤ l) (hL : 0 ≤ L) :
    (days l L).real univ ≤ l := by
  rw [days_size]
  exact max_le (by linarith) hl

lemma MomentInput.slices (hL : 0 ≤ L) (hc : 0 ≤ C) (hb : 1 < b)
    (hg : ∀ᵐ w ∂P, Q.exhausts w ∧ Q.slows m l C w)
    (he : MomentInput P Q m l C L M)
    (hi : AEMeasurable (Function.uncurry (Q.charged a b L M)) (P.prod (days l L))) :
    ∀ᵐ u ∂days l L, Budget P (fun w => Q.charged a b L M w u) (exp (M+C*price a b)) := by
  filter_upwards [days_in l L,he.balance,hi.aestronglyMeasurable.prodMk_right] with u hu h₁ h₂
  exact charged_at hu.1.le hL hc hb hg h₁ h₂.aemeasurable

theorem charged_mean (hl : 0 < l) (hL : 0 ≤ L) (hc : 0 ≤ C) (hb : 1 < b)
    (hg : ∀ᵐ w ∂P, Q.exhausts w ∧ Q.slows m l C w)
    (he : MomentInput P Q m l C L M)
    (hi : AEMeasurable (Function.uncurry (Q.charged a b L M)) (P.prod (days l L))) :
    Integrable (Function.uncurry (Q.charged a b L M)) (P.prod (days l L)) ∧
    bracketMean P (Q.charged a b L M) l L ≤ exp (M+C*price a b) := by
  have hs := he.slices hL hc hb hg hi
  have hm := hi.aestronglyMeasurable
  refine ⟨(integrable_prod_iff' hm).mpr ⟨hs.mono fun _ h => h.int,?_⟩,?_⟩
  · refine (integrable_const (exp (M+C*price a b))).mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hs] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_congr_ae (hu.nn.mono fun _ h => Real.norm_of_nonneg h)).le.trans hu.le
  rw [bracketMean,div_le_iff₀ hl]
  have h₁ := integral_mono_of_nonneg (hs.mono fun _ h => integral_nonneg_of_ae h.nn)
    (integrable_const _) (hs.mono fun _ h => h.le)
  rw [integral_const,smul_eq_mul] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_right (days_le hl.le hL) (exp_pos _).le).trans_eq
    (mul_comm _ _))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.days_le
#print axioms StableHeat.Growth.Sampling.MomentInput.slices
#print axioms StableHeat.Growth.Sampling.charged_mean

