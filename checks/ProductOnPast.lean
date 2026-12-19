import checks.CurveIncrement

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

lemma product_on (h : Driver Q ℱ s t D O R) (hv : Multiplier Q ℱ s t O₂ R₂)
    (hA : MeasurableSet[ℱ s] A) :
    Balance (Q.restrict A) s t (payout O₂ D) (earning O₂ R₂ O R) := by
  let I := A.indicator fun _ => (1:ℝ)
  have hI : Multiplier Q ℱ s t (fun w => I w.1) 0 :=
    Multiplier.const Q ℱ s t (measurable_const.indicator hA) (C := 1)
      (Eventually.of_forall fun w => by by_cases hw : w ∈ A <;> simp [I,hw])
  have hE := h.product (hI.mul hv h.le)
  have hA' := ℱ.le _ _ hA
  have he (r : ℝ) :
      (∫ w, payout (fun q => I q.1 * O₂ q) D r w ∂Q) = ∫ w in A, payout O₂ D r w ∂Q := by
    rw [← integral_indicator hA']
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ A <;> simp [payout,I,hw]
  have hh := hE.value
  rw [he,he] at hh
  refine ⟨(h.product hv).int.mono_measure (Dynkin.clock_le Measure.restrict_le_self),?_⟩
  unfold clock
  rw [Measure.restrict_prod_eq_prod_univ,← integral_indicator (hA'.prod MeasurableSet.univ)]
  refine (integral_congr_ae ?_).trans hh
  filter_upwards with q
  by_cases hw : q.1 ∈ A <;> simp [earning,I,hw]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.product_on

