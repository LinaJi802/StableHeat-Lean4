import checks.NoiseBracket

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


lemma young_abs (hh : 0 < h) (hk : 0 < k) (x y : ℝ) :
    2 * √(h*k) * |x*y| ≤ h*x^2 + k*y^2 := by
  rw [sqrt_mul hh.le,abs_mul]
  have hn := sq_nonneg (√h * |x| - √k * |y|)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hh.le,sq_sqrt hk.le,sq_abs,sq_abs] at hn
  linarith only [hn]

lemma weighted_cs {Z : Ω → ℝ} (hu : MemLp U 2 Q) (hz : MemLp Z 2 Q)
    (hh : 0 < h) (hk : 0 < k)
    (hu' : (∫ w, U w ^ 2 ∂Q) ≤ C / h * r)
    (hz' : (∫ w, Z w ^ 2 ∂Q) ≤ C / k * r) :
    |∫ w, U w * Z w ∂Q| ≤ C * r / √(h*k) := by
  have hi : Integrable (fun w => U w * Z w) Q := hu.integrable_mul hz
  have h₁ := hu.integrable_sq.const_mul h
  have h₂ := hz.integrable_sq.const_mul k
  have h₃ := integral_mono (g := fun w => h*U w^2 + k*Z w^2) (hi.abs.const_mul (2 * √(h*k))) (h₁.add h₂)
    (fun w => young_abs hh hk (U w) (Z w))
  simp only [integral_add h₁ h₂,integral_const_mul] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hu' hh.le
  have h₅ := mul_le_mul_of_nonneg_left hz' hk.le
  rw [← mul_assoc,mul_div_cancel₀ _ hh.ne'] at h₄
  rw [← mul_assoc,mul_div_cancel₀ _ hk.ne'] at h₅
  refine abs_integral_le_integral_abs.trans ((le_div_iff₀ (by positivity : 0 < √(h*k))).mpr ?_)
  linarith only [h₃,h₄,h₅]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.young_abs
#print axioms StableHeat.Growth.Dyadic.weighted_cs

