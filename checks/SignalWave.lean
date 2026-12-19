import checks.NoiseCross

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

lemma Signal.wave (hh : 0 < h) (hb : K ≤ 2*B) (hc : B = C/h) :
    Wave Q ℱ T h (4*C) (noisePart D R) := by
  refine ⟨hD.time, hh, fun _ hr => hD.noise_read hr,fun _ hr => hD.noise_lp hr,
    fun _ hr => (hD.second_moment h₂ hr).trans (mul_le_mul_of_nonneg_right ?_ hr.1),
    fun _ hr => hD.noise_cond hr.1 hr.2 le_rfl⟩
  rw [mul_div_assoc,← hc]
  linarith only [hb]

omit hD h₂ [IsProbabilityMeasure Q] in
lemma scaled_rate (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 < L) (hh : 0 < h) :
    (L*h^(-p a))^(a-1) = L^(a-1)/h := by
  rw [eq_div_iff hh.ne']
  linarith only [scale_rate ha hL hh]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.Signal.wave
#print axioms StableHeat.Growth.Dyadic.scaled_rate

