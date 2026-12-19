import checks.CompensatedSquares

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem background_square (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hp : p a < 10/9) (hb : b ∈ Icc (0:ℝ) 1) (hr : 0 < r)
    (hD : 0 < D) (hc : 0 ≤ C) (x) :
    let φ := guardTest a C
    let V := infiniteTest a r x
    let Δ := fun q : ℝ × ℝ => bg a (zoom a r x φ) g q.1 * q.2
    let W := sqTest a φ
    Integrable (fun q => Δ q ^ 2) (dIH a b D r V f g) ∧
    (∫ q, Δ q ^ 2 ∂dIH a b D r V f g) ≤
      4 * (bar a r x g W + D⁻¹ * spread (zoom a r x W) f g) := by
  let φ := guardTest a C
  let W := sqTest a φ
  have hh := guard_moment S ha hp hb hr hD hc x
  have he := under_tilt S ha hb.1 hr.le (infinite_data ha hr x) hD
    (H := fun q => (bg a (zoom a r x φ) g q.1 * q.2)^2) hh.1
  have hw : Data W := guard_square ha hp hc
  have hn : 0 ≤ bar a r x g W := S.low.pair_nn (zoom_data hw hr a x).nn
  have ht : a*(a-1) ≤ 4 := by nlinarith [ha.1,ha.2]
  refine ⟨he.1,he.2.le.trans (hh.2.trans ?_)⟩
  dsimp only [W,φ] at hn ⊢
  rw [mul_add,inv_mul_eq_div]
  exact add_le_add (mul_le_mul_of_nonneg_right ht hn) le_rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.background_square

