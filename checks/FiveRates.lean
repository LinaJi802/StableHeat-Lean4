import checks.LocalLogs

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! One deterministic upper bound for all five rates. -/
variable {M : ℝ}

structure LogRates.Below (P : LogRates) (M : ℝ) : Prop where
  cost : |P.cost| ≤ M
  like : |P.like| ≤ M
  gap : |P.gap| ≤ M
  likeVar : |P.likeVar| ≤ M
  gapVar : |P.gapVar| ≤ M

def rateRoof (a h M : ℝ) :=
  let B := localCap a h M
  B + (1 + B*logConstant a) + bracketConstant a * (B+1)

theorem five_rates (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hD : 0 < D) (hm : max (SPDE.total f) D⁻¹ ≤ M)
    (hh : 0 < h) (ht : r ∈ Icc h 2) (hp : p a < 10/9)
    (he : D = spread (infiniteTest a r x) f g) (hu : D ≤ 1) :
    (rates a D r x f g).Below (rateRoof a h M) := by
  let V := infiniteTest a r x
  let P := rates a D r x f g
  have hd := infinite_data ha hr x
  have H := rates_control S ha hp hr he hD hu
  obtain ⟨hc,hv⟩ := forces_bounded S ha hr hD hm hh ht x
  have hy := likelihood_rates S ha hd hD hr.le
  obtain ⟨hg,hw⟩ := local_gap S ha hr hp he hD
  have hF : U a r V g ≤ localCap a h M :=
    (le_add_of_nonneg_right (J_nn S ha hd hD hr.le)).trans hc
  have h₁ : 0 ≤ P.like := hy.1.2.1
  have h₂ : 0 ≤ P.likeVar := hy.2.1.2.1
  have h₃ := H.nonneg.trans hc
  have h₄ := mul_nonneg h₃ (logConstant_nn a)
  have h₅ := mul_nonneg (bracketConstant_pos ha).le (add_nonneg h₃ zero_le_one)
  have h₆ := mul_le_mul_of_nonneg_right hv (logConstant_nn a)
  have h₇ := H.gapVar.trans (mul_le_mul_of_nonneg_left (add_le_add hc (le_refl 1))
    (bracketConstant_pos ha).le)
  have h₈ := hg.trans (add_le_add hF h₆)
  unfold rateRoof
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg H.nonneg]
    linarith only [hc,h₄,h₅]
  · rw [abs_of_nonneg h₁]
    linarith only [H.like,hc,h₃,h₄,h₅]
  · exact abs_le.mpr ⟨by linarith only [H.gap,H.nonneg,h₃,h₄,h₅],
      by linarith only [h₈,h₅]⟩
  · rw [abs_of_nonneg h₂]
    linarith only [H.likeVar,hc,h₃,h₄,h₅]
  rw [abs_of_nonneg hw]
  linarith only [h₇,h₃,h₄]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.LogRates.Below
#print axioms StableHeat.Growth.Sampling.five_rates

