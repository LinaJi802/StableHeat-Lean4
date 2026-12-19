import checks.SeparatedCovariance

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

lemma prob_integral_range {Q : Measure Ω} [IsProbabilityMeasure Q] {Z : Ω → ℝ}
    (hb : ∀ ω, Z ω ∈ Icc (0:ℝ) 1) :
    (∫ ω, Z ω ∂Q) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun ω => (hb ω).1,(le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]
    exact (hb ω).2
  · simp

lemma unit_mul {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

lemma basic_covariance (H : Spot N μ X w ε T x) (hf : Data f) (hg : Data g) :
    |covariance (biased P a ε w T x) (variableZ X T x f) (variableZ X T x g)| ≤ 1 := by
  let Q := biased P a ε w T x
  have hp : IsProbabilityMeasure Q := H.prob
  have hb {k} (hk : Data k) (ω) : variableZ X T x k ω ∈ Icc (0:ℝ) 1 :=
    Ioc_subset_Icc_self (Z_bd _ _ hk)
  have h₁ := prob_integral_range (Q := Q) (Z := fun ω =>
    variableZ X T x f ω * variableZ X T x g ω) (fun ω => unit_mul (hb hf ω) (hb hg ω))
  have h₂ := unit_mul (prob_integral_range (Q := Q) (hb hf)) (prob_integral_range (Q := Q) (hb hg))
  unfold covariance
  dsimp [Q] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩

lemma Window.close (I : Window h l) (ha : a ∈ Ioo (1:ℝ) 2) (hr : I.third < 1) :
    1 ≤ exp (6*omega a)*(h/l)^(2*omega a) := by
  rw [← (I.error_forms a).2,(I.error_forms a).1,← exp_add,one_le_exp_iff]
  nlinarith [(six_omega ha).1]

end StableHeat.Mix

#print axioms StableHeat.Mix.basic_covariance
#print axioms StableHeat.Mix.Window.close

