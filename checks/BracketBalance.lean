import checks.SquaredNoise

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

theorem Signal.bracket_law (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (ha : MeasurableSet[ℱ s] A) :
    Balance (Q.restrict A) s t (fun r w => noisePart D R r w ^ 2) (bracketRate O R R₂) := by
  have hk := hD.continuous_part.on hs hst ht
  have h₁ := h₂.law _ _ hs hst ht A ha
  have h₃ := product_on (hD.driver hs hst ht) hk ha
  have h₄ := curve_balance (hk.mul hk hst) hst A
  refine ((h₁.add h₄).sub (h₃.add h₃)).congr ?_ ?_
  · filter_upwards with q
    unfold earning bracketRate
    ring
  rw [hD.square_state ⟨hs.trans hst,ht⟩,hD.square_state ⟨hs,hst.trans ht⟩]
  ring

omit [IsProbabilityMeasure Q] in
lemma Signal.bracket_pred : Past ℱ (bracketRate O R R₂) := by
  let _ := pred ℱ
  exact h₂.cost.sub ((measurable_const.mul hD.past).mul hD.cost)

omit [IsProbabilityMeasure Q] in
lemma Signal.bracket_cap :
    ∀ᵐ q ∂clock Q 0 T, |bracketRate O R R₂ q| ≤ K + 2*B := by
  filter_upwards [hD.cap,h₂.cap,hD.version,clock_time Q 0 T] with q hr hi ho ht
  have hu := hD.unit _ (Ioc_subset_Icc_self ht) q.1
  refine (abs_sub _ _).trans (add_le_add hi ?_)
  rw [abs_mul,abs_mul,ho,abs_of_nonneg hu.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (by linarith only [hu.2]) hr (abs_nonneg _) (by norm_num)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.Signal.bracket_law
#print axioms StableHeat.Growth.Dyadic.Signal.bracket_pred
#print axioms StableHeat.Growth.Dyadic.Signal.bracket_cap

