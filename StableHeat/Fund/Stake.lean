import StableHeat.Account.Test
import StableHeat.Heat.Constant

/-! A bounded change of the past law at a deterministic starting time. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


structure Stake (P : Measure Ω) (ℱ : Filtration ℝ m) (s : ℝ) (I : Ω → ℝ) : Prop where
  read : Measurable[ℱ s] I
  nn : 0 ≤ᵐ[P] I
  bound : ∃ C, ∀ᵐ ω ∂P, |I ω| ≤ C
  one : (∫ ω, I ω ∂P) = 1

namespace Stake

omit [IsProbabilityMeasure P] in
lemma meas (h : Stake P ℱ s I) : Measurable I := h.read.mono (ℱ.le _) le_rfl
omit [IsProbabilityMeasure P] in
lemma int (h : Stake P ℱ s I) : Integrable I P := integrable_of_integral_eq_one h.one
omit [IsProbabilityMeasure P] in
lemma budget (h : Stake P ℱ s I) : Budget P I 1 := ⟨h.nn,h.int,h.one.le⟩

omit [IsProbabilityMeasure P] in
lemma event (hA : MeasurableSet[ℱ s] A) (hp : 0 < P.real A) :
    Stake P ℱ s (A.indicator fun _ => (P.real A)⁻¹) := by
  refine ⟨measurable_const.indicator hA,ae_of_all _ fun _ =>
    indicator_nonneg (fun _ _ => (inv_pos.mpr hp).le) _,⟨(P.real A)⁻¹,ae_of_all _ fun ω => ?_⟩,?_⟩
  · by_cases h : ω ∈ A <;> simp [h,abs_of_pos hp,hp.le]
  · rw [integral_indicator (ℱ.le _ _ hA),setIntegral_const,smul_eq_mul,mul_inv_cancel₀ hp.ne']

lemma oneStake (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ m) (s) :
    Stake P ℱ s 1 :=
  ⟨measurable_const,ae_of_all _ fun _ => zero_le_one,
    ⟨1,ae_of_all _ fun _ => abs_one.le⟩,by simp⟩

omit [IsProbabilityMeasure P] in
lemma advance (h : Stake P ℱ s I) (ht : s ≤ t) : Stake P ℱ t I :=
  ⟨h.read.mono (ℱ.mono ht) le_rfl,h.nn,h.bound,h.one⟩

omit [IsProbabilityMeasure P] in
lemma share (h : Stake P ℱ s I) {f : Ω → ℝ} (hf : Measurable f)
    (hn : 0 ≤ᵐ[P] f) (hc : ∀ᵐ ω ∂P, 0 < I ω → f ω ≤ C) (hC : 0 ≤ C) :
    Budget P (fun ω => I ω * f ω) C := by
  have hh := (h.budget.scale hC)
  rw [mul_one] at hh
  refine hh.mono (h.meas.mul hf)
    (by filter_upwards [h.nn,hn] with ω h₁ h₂; exact mul_nonneg h₁ h₂) ?_
  filter_upwards [h.nn,hc] with ω hw he
  rw [mul_comm]
  rcases (show 0 ≤ I ω from hw).eq_or_lt with h₁|h₁
  · simp [← h₁]
  exact mul_le_mul_of_nonneg_right (he h₁) hw

end Stake

namespace Twin

lemma mass_meas : Measurable mass := by
  simpa only [eval_one] using eval_meas (BB.const 1)

omit [IsProbabilityMeasure P] in
lemma cap_read (H : Twin N μ η X Y u u') (ht : 0 ≤ t) :
    Measurable[ℱ t] (capital X Y t) :=
  (mass_meas.comp (H.high.adapted _ ht)).sub
    (mass_meas.comp (H.low.adapted _ ht))

lemma cap_int (H : Twin N μ η X Y u u') (ht : t ∈ Icc (0:ℝ) 1) : Integrable (capital X Y t) P :=
  ((H.high.shrink ht.2).mass_bound ht.1).1.sub ((H.low.shrink ht.2).mass_bound ht.1).1

lemma diff_set (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t) (h₁ : t ≤ 1)
    (hA : MeasurableSet[ℱ s] A)
    (hf : Data f) :
    (∫ ω in A, difference (X t ω) (Y t ω) f ∂P) =
      ∫ ω in A, difference (X s ω) (Y s ω) (Heat.P (t-s) f) ∂P := by
  have ht := hs.trans hst
  have hg := hf.propagate (t-s)
  unfold difference
  rw [integral_sub ((H.high.shrink h₁).eval_integrable ht hf).integrableOn ((H.low.shrink h₁).eval_integrable ht hf).integrableOn,
    integral_sub ((H.high.shrink (hst.trans h₁)).eval_integrable hs hg).integrableOn ((H.low.shrink (hst.trans h₁)).eval_integrable hs hg).integrableOn,
    (H.high.shrink h₁).mean_set H.ha hf hs hst hA,(H.low.shrink h₁).mean_set H.ha hf hs hst hA]

lemma cap_set (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t) (h₁ : t ≤ 1)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, capital X Y t ω ∂P) = ∫ ω in A, capital X Y s ω ∂P := by
  simpa only [capital,difference,eval_one,P_const,show Heat.P (t-s) (fun _ => 1) = fun _ => 1
    from funext (P_const _ _)] using H.diff_set hs hst h₁ hA (constant_data zero_le_one)

lemma cap_law (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (P.withDensity (fun ω => ENNReal.ofReal (capital X Y t ω))).trim (ℱ.le s) =
    (P.withDensity (fun ω => ENNReal.ofReal (capital X Y s ω))).trim (ℱ.le s) := by
  refine @Measure.ext _ (ℱ s) _ _ fun E hE => ?_
  rw [trim_measurableSet_eq (ℱ.le _) hE,trim_measurableSet_eq (ℱ.le _) hE,
    withDensity_apply _ (ℱ.le _ _ hE),withDensity_apply _ (ℱ.le _ _ hE),
    ← ofReal_integral_eq_lintegral_ofReal (H.cap_int ⟨hs.trans hst,ht⟩).integrableOn
      (ae_restrict_of_ae (H.capital_nn ⟨hs.trans hst,ht⟩)),
    ← ofReal_integral_eq_lintegral_ofReal (H.cap_int ⟨hs,hst.trans ht⟩).integrableOn
      (ae_restrict_of_ae (H.capital_nn ⟨hs,hst.trans ht⟩)),H.cap_set hs hst ht hE]

lemma cap_weight (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hm : Measurable[ℱ s] I) (hn : 0 ≤ᵐ[P] I) :
    (∫⁻ ω, ENNReal.ofReal (I ω * capital X Y s ω) ∂P) =
    ∫⁻ ω, ENNReal.ofReal (I ω * capital X Y t ω) ∂P := by
  have he (v : ℝ) (hv : 0 ≤ v) :
      (∫⁻ ω, ENNReal.ofReal (I ω * capital X Y v ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (I ω) ∂(P.withDensity
        (fun ω => ENNReal.ofReal (capital X Y v ω))).trim (ℱ.le s) := by
    rw [lintegral_trim (ℱ.le _) hm.ennreal_ofReal,
      lintegral_withDensity_eq_lintegral_mul _ ((H.cap_read hv).mono (ℱ.le _) le_rfl).ennreal_ofReal
        (hm.mono (ℱ.le _) le_rfl).ennreal_ofReal]
    exact lintegral_congr_ae (hn.mono fun ω hw => by simp only [Pi.mul_apply,ENNReal.ofReal_mul (show 0 ≤ I ω from hw),mul_comm])
  rw [he s hs,he t (hs.trans hst),H.cap_law hs hst ht]

end Twin
end StableHeat.Growth
