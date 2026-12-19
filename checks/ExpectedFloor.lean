import checks.FinalIncrement

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Removing the additional localizations in the lower estimate.
Fatou is applied to 1 + loss allowance − centered increment. This
keeps the result valid without uniform integrability of the noise. -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {I W' : Ω → ℝ} {M : ℕ → Ω → ℝ}

lemma unit_budget [IsFiniteMeasure P] (hm : AEMeasurable I P)
    (h : ∀ᵐ w ∂P, I w ∈ Icc 0 1) : Budget P I (P.real univ) := by
  have hi := (integrable_const (μ := P) (1:ℝ)).mono' hm.aestronglyMeasurable
    (h.mono fun _ he => (Real.norm_of_nonneg he.1).le.trans he.2)
  have he := integral_mono_ae hi (integrable_const (1:ℝ)) (h.mono fun _ h => h.2)
  rw [integral_const,smul_eq_mul,mul_one] at he
  exact ⟨h.mono fun _ h => h.1,hi,he⟩

theorem expected_floor [IsProbabilityMeasure P] (hc : 0 ≤ c)
    (hi : AEMeasurable I P) (hw : Integrable W' P)
    (hm : ∀ n, Centered P (M n))
    (h : ∀ᵐ w ∂P, I w ∈ Icc 0 1 ∧ 0 ≤ W' w ∧
      (∀ n, M n w ≤ 1+W' w) ∧ (∀ᶠ n in atTop, c + M n w ≤ I w + W' w)) :
    c ≤ (∫ w, I w ∂P) + ∫ w, W' w ∂P := by
  have h₁ := unit_budget hi (h.mono fun _ h => h.1)
  have h₂ : Budget P (fun w => 1+W' w) (1+∫ w, W' w ∂P) := by
    have hv : Budget P W' (∫ w, W' w ∂P) := ⟨h.mono fun _ h => h.2.1,hw,le_rfl⟩
    simpa only [probReal_univ,mul_one] using (Budget.constant P zero_le_one).add hv
  have ht : Budget P (fun w => 1+c-I w) (1+∫ w, W' w ∂P) := by
    refine stopped_fatou h₂ (fun n => (hm n).scale (-1))
      (aemeasurable_const.sub hi) ?_ ?_ ?_
    · filter_upwards [h] with w hh
      change 0 ≤ 1+c-I w
      linarith only [hh.1.2,hc]
    · filter_upwards [h] with w hh n
      linarith only [hh.2.2.1 n]
    filter_upwards [h] with w hh
    filter_upwards [hh.2.2.2] with n hn
    linarith only [hn]
  have hh := ht.le
  rw [integral_sub (integrable_const _) h₁.int,integral_const,probReal_univ,one_smul] at hh
  linarith only [hh]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.unit_budget
#print axioms StableHeat.Growth.Sampling.expected_floor

