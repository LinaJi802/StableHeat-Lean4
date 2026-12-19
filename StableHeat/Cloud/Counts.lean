import StableHeat.Cloud.Insert

/-! The count on any set of finite intensity is integer-valued.
The proof uses only positivity and the insertion identity. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] (m : Measure E) [SigmaFinite m]
  {B : Set E} {H : Config E → ℝ≥0∞}

lemma count_add (ω : Config E) {x} (hx : x ∈ B) :
    N (add m ω x) B = N ω B + 1 := by
  rw [add_N,add_apply,Measure.dirac_apply_of_mem hx]

lemma weighted (hB : MeasurableSet B) (h : Measurable H) :
    (∫⁻ ω, H ω*N ω B ∂prob m) = ∫⁻ ω, ∫⁻ x in B, H (add m ω x) ∂m ∂prob m := by
  let f := fun (ω : Config E) => B.indicator (fun _ => H ω)
  have hm : Measurable (uncurry f) :=
    (h.comp measurable_fst).indicator (measurable_snd hB)
  have he := insertion m hm
  have hl (ω) : (∫⁻ x, f ω x ∂N ω) = H ω*N ω B := by
    rw [show f ω = B.indicator (fun _ => H ω) by rfl,lintegral_indicator hB,setLIntegral_const]
  have hr (ω) : (∫⁻ x, f (add m ω x) x ∂m) = ∫⁻ x in B, H (add m ω x) ∂m := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B
    · simp only [f,indicator_of_mem hx]
    · simp only [f,indicator_of_notMem hx]
  exact (lintegral_congr hl).symm.trans (he.trans (lintegral_congr hr))

lemma mean_count (hB : MeasurableSet B) : (∫⁻ ω, N ω B ∂prob m) = m B := by
  simpa only [one_mul,setLIntegral_const,lintegral_const,measure_univ,mul_one,Measure.restrict_apply_univ] using
    weighted m hB (measurable_const (a := (1:ℝ≥0∞)))

lemma finite_count (hB : MeasurableSet B) (hf : m B < ∞) :
    ∀ᵐ ω ∂prob m, N ω B < ∞ :=
  ae_lt_top (mN_eval hB) ((mean_count m hB).trans_ne hf.ne)

lemma discrete (hB : MeasurableSet B) (n : ℕ) :
    ∀ᵐ ω ∂prob m, N ω B < n → ∃ k : ℕ, N ω B = k := by
  induction n with
  | zero => simp
  | succ n ih =>
    let D := {ω : Config E | N ω B < (n+1:ℕ) ∧ N ω B ∉ range (Nat.cast : ℕ → ℝ≥0∞)}
    have hd : MeasurableSet D := (measurableSet_lt (mN_eval hB) measurable_const).inter
      (mN_eval hB (countable_range _).measurableSet.compl)
    have h : Measurable (D.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hd
    have he := weighted m hB h
    have hr : (∫⁻ ω, ∫⁻ x in B, D.indicator (fun _ => (1:ℝ≥0∞)) (add m ω x) ∂m ∂prob m) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ih] with ω hw
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem hB] with x hx
      apply indicator_of_notMem
      rintro ⟨h₁,h₂⟩
      rw [count_add m ω hx,Nat.cast_succ] at h₁
      obtain ⟨k,hk⟩ := hw (lt_of_add_lt_add_right h₁)
      exact h₂ ⟨k+1,by rw [count_add m ω hx,Nat.cast_succ,hk]⟩
    have hh := (lintegral_eq_zero_iff (h.mul (mN_eval hB))).mp (he.trans hr)
    filter_upwards [hh] with ω hw
    intro hu
    by_contra hn
    have hd' : ω ∈ D := ⟨hu,fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩⟩
    simp only [Pi.mul_apply,indicator_of_mem hd',one_mul,Pi.zero_apply] at hw
    exact hn ⟨0,by simpa using hw⟩

theorem integer_count (hB : MeasurableSet B) (hf : m B < ∞) :
    ∀ᵐ ω ∂prob m, ∃ k : ℕ, N ω B = k := by
  filter_upwards [finite_count m hB hf,ae_all_iff.mpr (discrete m hB)] with ω hw he
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hw.ne
  exact he n hn

end StableHeat.Cloud
