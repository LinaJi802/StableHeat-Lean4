import StableHeat.Cloud.Counts

/-! Computing a multiplicative functional by conditioning on the
number of points in a finite-intensity region. -/
noncomputable section
namespace StableHeat.Cloud
open Set MeasureTheory ProbabilityTheory Function Filter Real
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] (m : Measure E) [SigmaFinite m]
  {B : Set E} {H : Config E → ℝ≥0∞} {g : E → ℝ≥0∞} {r : ℝ}

def term (B : Set E) (H : Config E → ℝ≥0∞) (k : ℕ) :=
  {ω : Config E | N ω B = k}.indicator H
def coeff (m : Measure E) [SigmaFinite m] (B : Set E) (H : Config E → ℝ≥0∞) (k : ℕ) :=
  ∫⁻ ω, term B H k ω ∂prob m

lemma mterm (hB : MeasurableSet B) (h : Measurable H) (k) : Measurable (term B H k) :=
  h.indicator ((mN_eval hB) (measurableSet_singleton _))

lemma recur (hB : MeasurableSet B) (h : Measurable H) (hg : Measurable g)
    (hH : ∀ᵐ ω ∂prob m, ∀ x ∈ B, H (add m ω x) = g x * H ω) (k : ℕ) :
    (↑(k+1):ℝ≥0∞)*coeff m B H (k+1) = (∫⁻ x in B, g x ∂m)*coeff m B H k := by
  rw [coeff,coeff,← lintegral_const_mul _ (mterm hB h _),← lintegral_const_mul _ (mterm hB h _)]
  refine Eq.trans ?_ ((weighted m hB (mterm hB h (k+1))).trans ?_)
  · refine lintegral_congr fun ω => ?_
    by_cases he : N ω B = (↑(k+1):ℝ≥0∞)
    · rw [he,mul_comm]
    · simp only [term,indicator_apply,mem_ofPred,ite_eq_right he,mul_zero,zero_mul]
  · apply lintegral_congr_ae
    filter_upwards [hH] with ω hw
    rw [← lintegral_mul_const _ hg]
    apply setLIntegral_congr_fun hB
    intro x hx
    simp only [term,indicator_apply,mem_ofPred,count_add m ω hx,Nat.cast_succ,hw x hx]
    by_cases he : N ω B = k
    · simp [he]
    · have hh : N ω B + 1 ≠ (k:ℝ≥0∞)+1 := fun h' => he ((ENNReal.add_left_inj
        (by simp : (1:ℝ≥0∞) ≠ ∞)).mp h')
      simp [he,hh]

lemma sum_coeff (hB : MeasurableSet B) (hf : m B < ∞) (h : Measurable H) :
    ∑' n, coeff m B H n = ∫⁻ ω, H ω ∂prob m := by
  rw [show (fun n => coeff m B H n) = fun n => ∫⁻ ω, term B H n ω ∂prob m by rfl,
    ← lintegral_tsum (fun n => (mterm hB h n).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [integer_count m hB hf] with ω hw
  obtain ⟨n,hn⟩ := hw
  simp only [term,indicator_apply,mem_ofPred,hn,Nat.cast_inj,tsum_ite_eq']

lemma generate (hB : MeasurableSet B) (hf : m B < ∞) (h : Measurable H)
    (hg : Measurable g) (hr : 0 ≤ r) (he : (∫⁻ x in B, g x ∂m) = ENNReal.ofReal r)
    (hH : ∀ᵐ ω ∂prob m, ∀ x ∈ B, H (add m ω x) = g x * H ω) :
    (∫⁻ ω, H ω ∂prob m) = ENNReal.ofReal (exp r) * coeff m B H 0 := by
  have hu (n : ℕ) : coeff m B H n = ENNReal.ofReal (r^n/(n.factorial:ℝ))*coeff m B H 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply (ENNReal.mul_right_inj (by positivity : (↑(n+1):ℝ≥0∞) ≠ 0)
        (ENNReal.natCast_ne_top _)).mp
      rw [recur m hB h hg hH,he,ih,← mul_assoc,← mul_assoc,← ENNReal.ofReal_natCast (n+1),
        ← ENNReal.ofReal_mul hr,← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      field_simp
  have hk := NormedSpace.expSeries_div_hasSum_exp r
  rw [← Real.exp_eq_exp_ℝ] at hk
  rw [← sum_coeff m hB hf h,← hk.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun n => by positivity) hk.summable,← ENNReal.tsum_mul_right]
  exact tsum_congr hu

end StableHeat.Cloud
