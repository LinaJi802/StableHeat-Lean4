import checks.WindowMass

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q Q' : Windows Ω}
  {u M B K : ℝ}

omit [MeasurableSpace Ω] in
lemma missed_gate (Q : Windows Ω) (w : Ω) (hl : 0 ≤ L) (hM : 0 < M)
    (hu : u ∈ Ioo (l/2+L) (l-1)) :
    1-Q.admitted L M w u ≤ earlyFlag l (Q.T w) +
      M⁻¹ * prior l L (Q.T w) (Q.Y w) (Q.logPi w) u := by
  rw [Windows.admitted,inv_mul_eq_div]
  split
  · rw [sub_self]
    exact add_nonneg (flag_range _ _).1 (div_nonneg (prior_nn ..) hM.le)
  · exact (sub_zero (1:ℝ)).le.trans (missed hu hl hM ‹_›)

theorem admitted_mass [IsProbabilityMeasure P] (hl : 0 < l) (hL : 0 ≤ L) (hM : 0 < M)
    (hm : AEMeasurable (Function.uncurry (Q.admitted L M)) (P.prod (days l L)))
    (he : Budget P (fun w => earlyFlag l (Q.T w)) ε)
    {A : Ω → ℝ} (ha : Budget P A (B*l))
    (hp : ∀ᵐ w ∂P, Budget (days l L) (prior l L (Q.T w) (Q.Y w) (Q.logPi w)) (A w)) :
    bracketMean P (Q.admitted L M) l L ∈
      Icc ((days l L).real univ/l-ε-B/M) 1 := by
  have hu : ∀ᵐ w ∂P, ∀ᵐ t ∂days l L, Q.admitted L M w t ∈ Icc 0 1 :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => Q.admitted_range ..
  refine ⟨?_,unit_mean hl hL hm hu⟩
  have hi := finite_joint hm hu
  have hv := (he.scale hl.le).add (ha.scale (inv_nonneg.mpr hM.le))
  have hd := days_le hl.le hL
  have hx : ∀ᵐ w ∂P, (days l L).real univ - (∫ t, Q.admitted L M w t ∂days l L) ≤
      l*earlyFlag l (Q.T w) + M⁻¹*A w := by
    filter_upwards [hp,hi.prod_right_ae] with w hw hi'
    have h₁ := (Budget.constant (days l L) (flag_range l (Q.T w)).1).bigger
      (mul_le_mul_of_nonneg_right hd (flag_range _ _).1)
    have h₂ := h₁.add (hw.scale (inv_nonneg.mpr hM.le))
    have h₃ := integral_mono_ae ((integrable_const (1:ℝ)).sub hi') h₂.int
      ((days_in l L).mono fun _ h => missed_gate Q w hL hM h)
    rw [integral_sub' (integrable_const _) hi',integral_const,smul_eq_mul,mul_one] at h₃
    exact h₃.trans h₂.le
  have hh := (integral_mono_ae
    ((integrable_const ((days l L).real univ)).sub hi.integral_prod_left) hv.int hx).trans hv.le
  rw [integral_sub' (integrable_const _) hi.integral_prod_left,integral_const,
    probReal_univ,one_smul,← integral_prod _ hi,integral_prod_symm _ hi] at hh
  rw [bracketMean,le_div_iff₀ hl,sub_mul,sub_mul,div_mul_cancel₀ _ hl.ne']
  simp only [Function.uncurry,div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.missed_gate
#print axioms StableHeat.Growth.Sampling.admitted_mass

