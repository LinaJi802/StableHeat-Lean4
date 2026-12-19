import checks.WeightedCross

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


/-- Uniform control for processes observed over possibly different time horizons. -/
structure Wave (Q : Measure Ω) (ℱ : Filtration ℝ m) (T h C : ℝ) (D : ℝ → Ω → ℝ) : Prop where
  nonneg : 0 ≤ T
  size : 0 < h
  read : ∀ r ∈ Icc 0 T, Measurable[ℱ r] (D r)
  lp : ∀ r ∈ Icc 0 T, MemLp (D r) 2 Q
  second : ∀ r ∈ Icc 0 T, (∫ w, D r w ^ 2 ∂Q) ≤ C/h*r
  cond : ∀ s ∈ Icc 0 T, Q[D T | ℱ s] =ᵐ[Q] D s

variable [IsProbabilityMeasure Q]

lemma Wave.reduce (hd : Wave Q ℱ T h C D)
    (hs : s ∈ Icc 0 T) (hm : Measurable[ℱ s] U) (hi : MemLp U 2 Q) :
    (∫ w, U w * D T w ∂Q) = ∫ w, U w * D s w ∂Q := by
  have he := hd.lp T ⟨hd.nonneg,le_rfl⟩
  rw [← integral_condExp (ℱ.le s)]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
    (hi.integrable_mul he) (he.integrable (by norm_num)), hd.cond _ hs] with w hw hw'
  exact hw.trans (congrArg (U w * ·) hw')

lemma Wave.early (hd : Wave Q ℱ t h C D) (he : Wave Q ℱ T k C D₁) (ht : t ≤ T) :
    |∫ w, D t w * D₁ T w ∂Q| ≤ C*t/√(h*k) := by
  have hs : t ∈ Icc 0 t := ⟨hd.nonneg,le_rfl⟩
  have hr : t ∈ Icc 0 T := ⟨hd.nonneg,ht⟩
  rw [he.reduce hr (hd.read t hs) (hd.lp t hs)]
  exact weighted_cs (hd.lp t hs) (he.lp t hr) hd.size he.size (hd.second t hs) (he.second t hr)

theorem Wave.cross (hd : Wave Q ℱ t h C D) (he : Wave Q ℱ T k C D₁) :
    |∫ w, D t w * D₁ T w ∂Q| ≤ C*min t T/√(h*k) := by
  rcases le_total t T with ht | ht
  · rw [min_eq_left ht]; exact hd.early he ht
  rw [min_eq_right ht,mul_comm h k]
  simp_rw [mul_comm (D t _) (D₁ T _)]
  exact he.early hd ht

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.Wave
#print axioms StableHeat.Growth.Dyadic.Wave.reduce
#print axioms StableHeat.Growth.Dyadic.Wave.early
#print axioms StableHeat.Growth.Dyadic.Wave.cross

