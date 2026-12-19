import checks.TangentConvex

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Share
variable (W : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include W

lemma trunc_int (ht : t ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) :
    Integrable (fun w => Tangent.trunc b (Mₜ t w / m₀)) P := by
  have hm := (H.cap_read ht.1).mono (ℱ.le _) le_rfl
  refine ((((H.cap_int ht).div_const m₀).const_mul (b+1)).add (integrable_const (1/exp 1))).mono'
    ((Tangent.continuous b).measurable.comp (hm.div_const m₀)).aestronglyMeasurable ?_
  filter_upwards [H.capital_nn ht] with w hw
  rw [Real.norm_eq_abs]
  exact Tangent.abs_bound hb (div_nonneg hw W.positive.le)

/-- The two expectations in the first display in the proof of Lemma 4.1. -/
lemma trunc_le (hb : 0 ≤ b) :
    (∫ w, Tangent.trunc b (Mₜ 1 w / m₀) ∂P) ≤
      ∫ w, min (b+1) (log (Mₜ 1 w / m₀)) ∂Q₀ := by
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hi := W.paid_int (add_nonneg hb zero_le_one)
  change _ ≤ ∫ w, capped (b+1) m₀ (Mₜ 1 w) ∂Q₀
  rw [W.expect ht hi.1,← integral_div]
  refine integral_mono_ae (W.trunc_int ht hb) (hi.2.1.div_const _) ?_
  filter_upwards [H.capital_nn ht] with w hw
  rw [← div_mul_eq_mul_div]
  exact Tangent.upper b (div_nonneg hw W.positive.le)

theorem truncated_expectation (n : ℕ)
    (hL : (∫ w, min ((n:ℝ)+1) (log (Mₜ 1 w / m₀)) ∂Q₀) < L) :
    (∫ w, Tangent.trunc n (Mₜ 1 w / m₀) ∂P) ≤
      (∫ w, min ((n:ℝ)+1) (log (Mₜ 1 w / m₀)) ∂Q₀) ∧
    (∫ w, min ((n:ℝ)+1) (log (Mₜ 1 w / m₀)) ∂Q₀) < L :=
  ⟨W.trunc_le (Nat.cast_nonneg n),hL⟩

end Share

end StableHeat.Growth

#print axioms StableHeat.Growth.Share.trunc_int
#print axioms StableHeat.Growth.Share.trunc_le
#print axioms StableHeat.Growth.Share.truncated_expectation

