import checks.GuardedMaximal
import checks.CombinedDriftLimit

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
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

omit m in
lemma earlier_energy (hle : ∀ w, τ w ≤ σ w) (ρ : Ω × Mark → ℝ≥0∞) (J : Fee Ω)
    (q : Ω × Mark) :
    bracket ρ (paidUntil τ J) q ≤ bracket ρ (paidUntil σ J) q := by
  rw [cut_bracket,cut_bracket]
  by_cases h : q.2.1 ≤ τ q.1
  · simp [paidUntil,h,h.trans (hle q.1)]
  simp only [paidUntil,ite_eq_right h]
  split
  · exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  exact le_rfl

theorem maximum_price [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hσ : Cutoff ℱ T σ)
    (hm : ∀ t ∈ Icc (0:ℝ) T, Measurable[ℱ t] (X t))
    (hr : ∀ᵐ w ∂Q, rightUpTo X σ w)
    (h : ∀ τ, Cutoff ℱ T τ → (∀ w, τ w ≤ σ w) →
      TerminalIntegral Q N T ρ (fun w => X (τ w) w) (paidUntil τ J))
    (hd : 0 ≤ d) :
    d^2 * Q.real (exceeds d X σ) ≤ ∫ w, debit a T (bracket ρ (paidUntil σ J)) w ∂Q := by
  let _ := N.usual
  let τ := absStop T d X σ
  have hl : ∀ w, τ w ≤ σ w := fun _ => min_le_left _ _
  have hc := h τ (absStop_cut hσ hm d) hl
  have hs := h σ hσ (fun _ => le_rfl)
  have he := hc.isometry C₀
  have hi := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    he.mart (d^2)
  have ha : exceeds d X σ ≤ᵐ[Q] {w | d^2 ≤ (X (τ w) w)^2} := by
    filter_upwards [hr] with w hw hh
    rw [←sq_abs (X (τ w) w)]
    exact pow_le_pow_left₀ hd (hits_maximum hσ hm hw hh) _
  have hu := ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae ha)
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg d)).trans (hi.trans ?_)
  rw [he.equals,(debit_integral hc.energy).2,(debit_integral hs.energy).2]
  exact integral_mono hc.energy hs.energy (earlier_energy hl ρ J)

theorem maximum_probability [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (C₀ : Balance N Q T ρ) (hσ : Cutoff ℱ T σ)
    (hm : ∀ t ∈ Icc (0:ℝ) T, Measurable[ℱ t] (X t))
    (hr : ∀ᵐ w ∂Q, rightUpTo X σ w)
    (h : ∀ τ, Cutoff ℱ T τ → (∀ w, τ w ≤ σ w) →
      TerminalIntegral Q N T ρ (fun w => X (τ w) w) (paidUntil τ J))
    (hb : ∀ᵐ w ∂Q, debit a T (bracket ρ (paidUntil σ J)) w ≤ B)
    (hd : 0 < d) :
    Q.real (exceeds d X σ) ≤ B/d^2 := by
  rw [le_div_iff₀' (by positivity)]
  refine (maximum_price C₀ hσ hm hr h hd.le).trans ?_
  have ht := integral_mono_ae (debit_integral (h σ hσ (fun _ => le_rfl)).energy).1
    (integrable_const B) hb
  rwa [integral_const,probReal_univ,one_smul] at ht

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.earlier_energy
#print axioms StableHeat.Growth.Sampling.Quadratic.maximum_price
#print axioms StableHeat.Growth.Sampling.Quadratic.maximum_probability

