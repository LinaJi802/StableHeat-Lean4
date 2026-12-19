import checks.HalfWeight

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h c R τ ε : ℝ}

lemma upper_on_points (h : Solution N μ X w) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ {t x}, DensityPoint P X w t x → τ ≤ t → ∀ b > 0,
      P.real {ω | w t ω x ∈ Ioc 0 b} ≤ C*b^q a (Lambda a) := by
  obtain ⟨C,hC,hc⟩ := h.density_upper ha hτ
  refine ⟨exp 1*C,by positivity,?_⟩
  intro t x hz hs b hb
  let A := {ω | 0 < w t ω x ∧ w t ω x ≤ b}
  let D := {ω | 0 < w t ω x}
  let H := fun ω => exp (-(b⁻¹*w t ω x))
  have hi := density_exp_int h (inv_pos.mpr hb).le t x
  have he : P.real A * exp (-1) ≤ ∫ ω in D, H ω ∂P := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine (integral_mono_ae (integrable_const _) hi.integrableOn ?_).trans
      (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => (exp_pos _).le)
        (ae_of_all _ fun _ hω => hω.1))
    have hm := h.predictable.sample t x
    have hA : MeasurableSet A := (measurableSet_lt (measurable_const (a := (0:ℝ))) hm).inter
      (measurableSet_le hm (measurable_const (a := b)))
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact exp_le_exp.mpr (neg_le_neg ((inv_mul_le_iff₀ hb).mpr (by simpa using hω.2)))
  have ht := he.trans (hc _ hs _ hz _ (inv_pos.mpr hb))
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),inv_rpow hb.le,rpow_neg hb.le,inv_inv] at ht
  exact ht.trans_eq (by ring)

theorem point_on_box (S : Solution N μ X w) (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0)
    (hτ : 0 < τ) (hT : τ ≤ T) (R : ℝ) :
    ∃ k > 0, ∃ K > 0, ∃ b₀ > 0, ∀ {t x}, DensityPoint P X w t x →
      t ∈ Icc τ T → |x| ≤ R → ∀ b ∈ Ioc (0:ℝ) b₀,
      P.real {ω | w t ω x ∈ Ioc 0 b} ∈
        Icc (k*b^q a (Lambda a)) (K*b^q a (Lambda a)) := by
  obtain ⟨D,hD,k,hk,hl⟩ := half_weight S ha hμ hτ hT R
  obtain ⟨K,hK,hu⟩ := upper_on_points S ha hτ
  have hd := zero_lt_one.trans hD
  have hp := pulse_pos a hτ
  refine ⟨k*D^(-q a (Lambda a)),by positivity,K,hK,D/pulse a τ,div_pos hd hp,?_⟩
  intro t x hz ht hx b hb
  have he : pulse a τ ≤ D/b := by
    rw [le_div_iff₀ hb.1,mul_comm]
    exact (le_div_iff₀ hp).mp hb.2
  have h := (hl hz ht hx he).2
  rw [div_div_cancel₀ hd.ne',div_rpow hd.le hb.1.le,show b^(-q a (Lambda a)) = (b^q a (Lambda a))⁻¹ from rpow_neg hb.1.le _,
    div_inv_eq_mul,← mul_assoc] at h
  exact ⟨h,hu hz ht.1 b hb.1⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.upper_on_points
#print axioms StableHeat.Mix.point_on_box

