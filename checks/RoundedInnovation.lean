import checks.GeneralInnovation

noncomputable section
namespace StableHeat.Truncated
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d s t r C : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {F : Poisson.Field Ω}
variable [IsProbabilityMeasure P]

lemma Tested.grid (h : Tested N X f F) (hf : Test f)
    (hc : ∀ᵐ w ∂P, IsCadlag (fun r => X (max r 0) w))
    (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ))) (n : ℕ) (hs : 0 ≤ s) (hst : s ≤ t) :
    LocalIntegral N s t (rounded F σ n s t) (upperOutput X f σ n s t) := by
  classical
  induction n generalizing s t with
  | zero =>
    let D := {w | σ w ≤ s}
    have hh := LocalIntegral.branch D (stop_le hσ s) (LocalIntegral.zero N s t)
      (h.step hf hc hs hst)
    convert hh using 1
    · ext w : 1
      by_cases hw : σ w ≤ s <;> simp [rounded,upperTime,D,hw,segmentField,funext_iff]
    · ext w
      by_cases hw : σ w ≤ s <;> simp [upperOutput,upperTime,D,hw]
  | succ n ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    have hh := (ih hs h₁).join (ih (hs.trans h₁) h₂) hs h₁ h₂
    have he : (fun w p => rounded F σ n s ((s+t)/2) w p +
        rounded F σ n ((s+t)/2) t w p) = rounded F σ (n+1) s t := by
      ext w p
      unfold rounded
      rw [(upper_split n hst _).1,(upper_split n hst _).2]
      exact split_segment _ _ _ h₁ _
    rw [he] at hh
    apply hh.congr
    filter_upwards [hc] with w hw
    unfold upperOutput
    rw [(upper_split n hst _).1,(upper_split n hst _).2]
    exact split_output hf hw hs h₁ _

end StableHeat.Truncated

#print axioms StableHeat.Truncated.Tested.grid

