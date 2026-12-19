import checks.ExponentialEffect

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

lemma Model.damping_diff (M : Model a) (he : 0 < ε) (hh : ε ≤ h)
    (J : Local a R 1 h f) (hg : Data g) (ht : 1 ≤ T) (μ x) :
    |damping μ a ε T x (fun y => f y+g y) - damping μ a ε T x f * damping μ a ε T x g| ≤
      2*(M.responseC R * mass μ)*(h/T)^ρ a (Lambda a) := by
  have h₁ := M.damping_effect he hh J hg ht μ x
  have h₂ := M.damping_effect he hh J data_zero ht μ x
  rw [mul_one] at h₁
  rw [damping_zero,mul_one] at h₂
  simp only [zero,add_zero] at h₂
  have hv := damping_bounds M.ha he (zero_lt_one.trans_le ht) hg μ x
  rw [mul_assoc,two_mul]
  refine (abs_sub_le _ (damping μ a ε T x g) _).trans (add_le_add h₁ ?_)
  rw [abs_sub_comm,← sub_one_mul,abs_mul,abs_of_nonneg hv.1.le]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans h₂

lemma damped_minor_bound {a b c X Y Z W C D B : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (h₁ : |X*Y-Z*W| ≤ C) (h₂ : |a-b*c| ≤ D)
    (hZ : Z ∈ Icc (0:ℝ) B) (hW : W ∈ Icc (0:ℝ) B) :
    |a*X*Y-b*c*Z*W| ≤ C+D*B^2 := by
  rw [show a*X*Y-b*c*Z*W = a*(X*Y-Z*W)+(a-b*c)*(Z*W) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg ha.1.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans h₁
  · rw [abs_mul,abs_mul,sq,abs_of_nonneg hZ.1,abs_of_nonneg hW.1]
    exact mul_le_mul h₂ (mul_le_mul hZ.2 hW.2 hW.1 (hZ.1.trans hZ.2))
      (mul_nonneg hZ.1 hW.1) ((abs_nonneg _).trans h₂)

end StableHeat.Mix

#print axioms StableHeat.Mix.Model.damping_diff
#print axioms StableHeat.Mix.damped_minor_bound

