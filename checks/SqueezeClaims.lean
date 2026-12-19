import checks.PositiveAtJumps

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}

def Dominates (Q : Measure Ω) (s t : ℝ) (C : ℝ) (F F' : Edges Ω) :=
  ∀ᵐ w ∂Q, ∀ l r, s ≤ l → l ≤ r → r ≤ t → |F w l r| ≤ C*F' w l r

lemma Dominates.upper (hd : Dominates Q s t C F F') :
    ∀ᵐ w ∂Q, Fine s t (fun l r => C*F' w l r - F w l r) := by
  filter_upwards [hd] with w hw l r hl he hr
  exact sub_nonneg.mpr ((le_abs_self _).trans (hw l r hl he hr))

lemma Dominates.lower (hd : Dominates Q s t C F F') :
    ∀ᵐ w ∂Q, Fine s t (fun l r => C*F' w l r + F w l r) := by
  filter_upwards [hd] with w hw l r hl he hr
  exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (hw l r hl he hr))

theorem Claim.squeeze [IsProbabilityMeasure P] (h : Claim Q N W s t F J c)
    (h' : Claim Q N W s t F' J' d) (C₀ : Balance N Q T ρ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hw : Weight ℱ Q s W) (hn : ∀ᵐ w ∂Q, 0 ≤ W w)
    (hd : Dominates Q s t C F F') (hi : Integrable (impulse ρ J') (roll Q a s t))
    (he : bill Q a s t W (impulse ρ J') = d) :
    Integrable (impulse ρ J) (roll Q a s t) ∧ bill Q a s t W (impulse ρ J) = c := by
  have hu := (h'.scale C).sub h
  have hl := (h'.scale C).add h
  have hc := hi.const_mul C
  have hj : Integrable (impulse ρ J) (roll Q a s t) := by
    have h₁ := hu.positive C₀ hs ht hd.upper
    have h₂ := hl.positive C₀ hs ht hd.lower
    rw [impulse_sub,impulse_scale] at h₁
    rw [impulse_add,impulse_scale] at h₂
    refine hc.mono' (C₀.meas.meas.ennreal_toReal.mul h.mark.meas).aestronglyMeasurable ?_
    filter_upwards [h₁,h₂] with q h₁ h₂
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨neg_le_iff_add_nonneg'.mpr h₂,sub_nonneg.mp h₁⟩
  have h₁ := hu.lower C₀ hs hst ht hw hn hd.upper
    (by rw [impulse_sub,impulse_scale]; exact hc.sub hj)
  have h₂ := hl.lower C₀ hs hst ht hw hn hd.lower
    (by rw [impulse_add,impulse_scale]; exact hc.add hj)
  rw [impulse_sub,impulse_scale,bill_sub hw hc hj,bill_scale,he] at h₁
  rw [impulse_add,impulse_scale,bill_add hw hc hj,bill_scale,he] at h₂
  exact ⟨hj,le_antisymm (le_of_add_le_add_left h₂) (by linarith only [h₁])⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Dominates.upper
#print axioms StableHeat.Growth.Sampling.Quadratic.Claim.squeeze

