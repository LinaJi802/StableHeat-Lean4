import checks.CompensateDrift

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


variable {D₁ D₂ : ℝ → Ω → ℝ} {O R B' O₂ R₂ : Ω × ℝ → ℝ}

variable [IsProbabilityMeasure Q]

variable (hD : Signal Q ℱ T D O R B)
variable (h₂ : Signal Q ℱ T (fun r w => D r w ^ 2) O₂ R₂ K)
include hD h₂

theorem Signal.square_martingale :
    Martingale (fun (i : Icc (0:ℝ) T) w =>
      noisePart D R i.val w ^ 2 - accumulated 0 (bracketRate O R R₂) (w,i.val))
      (Horizon.during ℱ T) Q :=
  compensate_martingale (D := fun r w => noisePart D R r w ^ 2) (hD.bracket_pred h₂)
    (.of_bound (hD.bracket_pred h₂).meas.aestronglyMeasurable (K+2*B)
      (by simpa only [Real.norm_eq_abs] using hD.bracket_cap h₂))
    (fun _ hr => (hD.noise_read hr).pow_const _)
    (fun _ hr => (hD.noise_lp hr).integrable_sq)
    (fun _ _ hs hst ht _ ha => hD.bracket_law h₂ hs hst ht ha)

theorem Signal.second_moment (hr : r ∈ Icc 0 T) :
    (∫ w, noisePart D R r w ^ 2 ∂Q) ≤ (K + 2*B)*r := by
  have he := (hD.bracket_law h₂ le_rfl hr.1 hr.2 MeasurableSet.univ).value
  simp only [Measure.restrict_univ,noise_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,integral_zero,sub_zero] at he
  have hx : ∀ᵐ q ∂clock Q 0 r, |bracketRate O R R₂ q| ≤ K + 2*B := ae_mono (clock_sub Q le_rfl hr.2) (hD.bracket_cap h₂)
  have hn := norm_integral_le_of_norm_le_const (f := bracketRate O R R₂) (μ := clock Q 0 r)
    (C := K + 2*B) (by simpa only [Real.norm_eq_abs] using hx)
  rw [he,Real.norm_eq_abs] at hn
  refine (le_abs_self _).trans (hn.trans_eq ?_)
  simp [clock,Measure.real,Measure.prod_prod,← univ_prod_univ,ENNReal.toReal_ofReal hr.1]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.Signal.square_martingale
#print axioms StableHeat.Growth.Dyadic.Signal.second_moment

