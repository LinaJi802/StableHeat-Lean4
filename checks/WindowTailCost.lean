import checks.WindowRemainder

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma window_cost_point (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (T n) (w : Ω) :
    (∫⁻ p, ENNReal.ofReal (segmentField (remainderField R d μ n) 0 T w p ^ 2)
        ∂StableHeat.intensity a) ≤
      ENNReal.ofReal (Cut.err a d) * lost n (padded T (R.field d μ) w) := by
  rw [markSquare_strip a T (remainder_known R d μ n) w,← band_measure,
    ← lintegral_indicator (band_meas T),lost,← lintegral_indicator (box_meas n).compl,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ band T
  · rw [indicator_of_mem hz]
    exact window_outside R ha hd μ T n w z hz
  rw [indicator_of_notMem hz]
  exact zero_le

lemma heat_tail_nn (μ : SPDE.State) (T : ℝ) (n : ℕ) : 0 ≤ tail (box n) (heatBox T μ) :=
  integral_nonneg (heatBox_nn _ _)

theorem window_cost (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) (n : ℕ) :
    Budget (P.prod (StableHeat.intensity a))
      (squareField (segmentField (remainderField R d μ n) 0 T))
        (Cut.err a d * tail (box n) (heatBox T μ)) := by
  have hm : Measurable (squareField (segmentField (remainderField R d μ n) 0 T)) :=
    ((remainder_known R d μ n).segment 0 T).meas.pow_const 2
  have hk := (Cut.err_pos ha hd).le
  refine Budget.of_cap hm (ae_of_all _ fun _ => sq_nonneg _) (mul_nonneg hk (heat_tail_nn _ _ _)) ?_
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable, ENNReal.ofReal_mul hk]
  refine le_trans (lintegral_mono (window_cost_point R ha hd μ T n)) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lost_expectation R ha hd μ hT n) _

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.window_cost_point
#print axioms Manuscript.Mesh.heat_tail_nn
#print axioms Manuscript.Mesh.window_cost

