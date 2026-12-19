import checks.ExceptionalRegions

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}

lemma rescale_bound {x y D : ℝ} {H : ℝ≥0∞}
    (hx : 0 ≤ x) (hd : 0 < D) (he : ENNReal.ofReal (D*y) ≤ H) :
    ENNReal.ofReal (x*y) ≤ ENNReal.ofReal (x/D) * H := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_right he (ENNReal.ofReal (x/D)))
  rw [← ENNReal.ofReal_mul (div_nonneg hx hd.le),← mul_assoc,div_mul_cancel₀ _ hd.ne']

theorem strict_control (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hk : 0 < k)
    (hξ : 0 < ξ) :
    ∃ C > 0, ∀ f g, Slice f → Slice g →
    ENNReal.ofReal (cut a k f g) ≤
      ENNReal.ofReal (ξ*profileCost a (exponent a) k f g) + ENNReal.ofReal C * H E f g := by
  obtain ⟨b,⟨hb,_⟩,hs,hu⟩ := choose_level ha hk hξ
  have hd := exponent_pos ha
  have hc := cap_pos a
  let ε := min (1/2) (ξ/(Both.cap a*k^exponent a))
  have he : 0 < ε := by unfold ε; positivity
  have hh : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have he' : ε*(Both.cap a*k^exponent a) ≤ ξ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨D,hD,h⟩ := strict_lower ha E hb he hh
  refine ⟨(2*b)^(1-a)/D,by positivity,fun f g hf hg => ?_⟩
  by_cases ht : Both.sum f g ≤ k
  swap
  · simp [cut,below,ht]
  rw [cut,below,ite_eq_left ht,profileCost,below,ite_eq_left ht]
  have hp := sum_nn hf hg
  have hm := rpow_nonneg hp (exponent a)
  have hw := bothF_nonnegative ha hf hg
  have hl : ξ*Both.sum f g^exponent a ≤ ξ*(Both.sum f g^exponent a+bothF a f g) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw) hξ.le
  rcases lt_or_ge (minor f g) b with h₁|h₁
  · apply le_add_right
    exact ENNReal.ofReal_le_ofReal ((small_average ha hf hg h₁.le).trans
      ((mul_le_mul_of_nonneg_right hs hm).trans hl))
  rcases lt_or_ge b⁻¹ (bothF a f g) with h₂|h₂
  · apply le_add_right
    exact ENNReal.ofReal_le_ofReal ((large_pairing ha hf hg ht hb h₂.le).trans
      ((mul_le_mul_of_nonneg_right hu hw).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm) hξ.le)))
  refine (ENNReal.ofReal_le_ofReal (strict_energy_bound ha hf hg he.le hb h₁)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_)
      (rescale_bound (by positivity) hD (h f g hf hg h₁ h₂))))
  rw [split_power ha hp,← mul_assoc,mul_assoc ε]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hp ht hd.le) hc.le) he.le).trans he') hm).trans hl

end Details

end Manuscript

#print axioms Manuscript.Details.rescale_bound
#print axioms Manuscript.Details.strict_control

