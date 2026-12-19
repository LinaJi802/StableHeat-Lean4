import checks.WeightedTruncation

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h c R τ ε : ℝ}

theorem half_weight (S : Solution N μ X w) (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0)
    (hτ : 0 < τ) (hT : τ ≤ T) (R : ℝ) :
    ∃ D > 1, ∃ k > 0, ∀ {t x L}, DensityPoint P X w t x →
      t ∈ Icc τ T → |x| ≤ R → pulse a τ ≤ L →
      outlier P w t x L D ≤ weightedPoint P w t x L / 2 ∧
      k*L^(-q a (Lambda a)) ≤ P.real {ω | w t ω x ∈ Ioc 0 (D/L)} := by
  obtain ⟨c,hc,_,_,hh⟩ := weighted_box S ha hμ hτ hT R
  obtain ⟨C,hC,hb⟩ := S.density_upper ha hτ
  let p := (2:ℝ)^(-q a (Lambda a))
  have hp : 0 < p := by unfold p; positivity
  let η := min 1 (c/2*p/C)
  have he : 0 < η := by unfold η; positivity
  have hη : η*C ≤ c/2*p := (le_div_iff₀ hC).mp (min_le_right ..)
  have hd : 1 < 16/η := by
    rw [one_lt_div he]
    exact (min_le_left (1:ℝ) _).trans_lt (by norm_num)
  refine ⟨16/η,hd,c/2,half_pos hc,?_⟩
  intro t x L hx ht hz hL
  have hl := (pulse_pos a hτ).trans_le hL
  have h₁ := (hh hx ht hz hL).1
  have h₂ := (outlier_bound S hl he t x).trans
    (mul_le_mul_of_nonneg_left (hb t ht.1 x hx (L/2) (half_pos hl)) he.le)
  have h₃ : outlier P w t x L (16/η) ≤ c/2 * L^(-q a (Lambda a)) := by
    rw [div_rpow hl.le (show (0:ℝ) ≤ 2 by norm_num)] at h₂
    apply h₂.trans
    change η * (C * (L^(-q a (Lambda a)) / p)) ≤ _
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ L^(-q a (Lambda a))/p)).trans
    exact le_of_eq (by field_simp)
  exact ⟨by linarith,by linarith [weighted_truncation S hl t x (16/η)]⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.half_weight

