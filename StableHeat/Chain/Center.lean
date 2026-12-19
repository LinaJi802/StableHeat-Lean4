import StableHeat.Chain.Variance

/-! Conditional estimates from bounds on past events and orthogonality in L². -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}

open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {J i j l₀ : ℕ} {D₀ : ℝ → Ω → ℝ} {Z : ℕ → Ω → ℝ}


omit [IsProbabilityMeasure P] in
lemma past_le (hm : Measurable[ℱ s] U) (hn : Measurable[ℱ s] V₀)
    (hi : Integrable U P) (hj : Integrable V₀ P)
    (he : ∀ A, MeasurableSet[ℱ s] A → (∫ ω in A, U ω ∂P) ≤ ∫ ω in A, V₀ ω ∂P) :
    U ≤ᵐ[P] V₀ := by
  refine ae_of_ae_trim (ℱ.le s) (ae_le_of_forall_setIntegral_le
    (hi.trim (ℱ.le _) hm.stronglyMeasurable) (hj.trim (ℱ.le _) hn.stronglyMeasurable) ?_)
  intro A hA _
  rw [← setIntegral_trim (ℱ.le _) hm.stronglyMeasurable hA,
    ← setIntegral_trim (ℱ.le _) hn.stronglyMeasurable hA]
  exact he A hA

lemma forecast_error (hm : Measurable[ℱ s] U) (hi : Integrable U P) (hj : Integrable V₀ P)
    (he : ∀ A, MeasurableSet[ℱ s] A →
      |(∫ ω in A, V₀ ω ∂P) - ∫ ω in A, U ω ∂P| ≤ C*P.real A) :
    ∀ᵐ ω ∂P, |P[V₀ | ℱ s] ω - U ω| ≤ C := by
  have h₁ : (fun ω => U ω - C) ≤ᵐ[P] P[V₀ | ℱ s] := by
    refine past_le (hm.sub measurable_const) stronglyMeasurable_condExp.measurable
      (hi.sub (integrable_const _)) integrable_condExp ?_
    intro A hA
    rw [setIntegral_condExp (ℱ.le _) hj hA,
      integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
    linarith only [(abs_le.mp (he A hA)).1]
  have h₂ : P[V₀ | ℱ s] ≤ᵐ[P] fun ω => U ω + C := by
    refine past_le stronglyMeasurable_condExp.measurable (hm.add measurable_const)
      integrable_condExp (hi.add (integrable_const _)) ?_
    intro A hA
    rw [setIntegral_condExp (ℱ.le _) hj hA,
      integral_add hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
    linarith only [(abs_le.mp (he A hA)).2]
  filter_upwards [h₁,h₂] with ω h k
  change U ω - C ≤ P[V₀ | ℱ s] ω at h
  change P[V₀ | ℱ s] ω ≤ U ω + C at k
  rw [abs_le]
  constructor <;> linarith

lemma orthogonal (hm : Measurable[ℱ s] U) (hi : MemLp U 2 P) (hj : MemLp V₀ 2 P) :
    (∫ ω, U ω*(P[V₀ | ℱ s] ω - V₀ ω) ∂P) = 0 := by
  simp only [mul_sub]
  have he := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
    (hi.integrable_mul hj) (hj.integrable (by norm_num))
  rw [integral_sub (f := fun ω => U ω * P[V₀ | ℱ s] ω) (g := fun ω => U ω * V₀ ω)
    (hi.integrable_mul (hj.condExp (by norm_num))) (hi.integrable_mul hj)]
  change (∫ ω, (U * P[V₀ | ℱ s]) ω ∂P) - (∫ ω, (U * V₀) ω ∂P) = 0
  rw [integral_congr_ae he.symm,integral_condExp (ℱ.le _),sub_self]

namespace Watch
variable (W₀ : Watch P ℱ T h δ b D₀)
include W₀

lemma lp (hr : r ∈ Icc (0:ℝ) T) : MemLp (D₀ r) 2 P :=
  unit_lp ((W₀.adapted _ hr).mono (ℱ.le _) le_rfl) (W₀.bound _ hr)

lemma error (hs : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, |P[D₀ t | ℱ s] ω - D₀ s ω| ≤ δ*((t-s)/h) :=
  forecast_error (W₀.adapted _ ⟨hs,hle.trans ht⟩)
    ((W₀.lp ⟨hs,hle.trans ht⟩).integrable (by norm_num))
    ((W₀.lp ⟨hs.trans hle,ht⟩).integrable (by norm_num)) (W₀.drift s t hs hle ht)

end Watch
end StableHeat.Growth
