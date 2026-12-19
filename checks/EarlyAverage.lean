import checks.AverageFromQuotient

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}

lemma time_floor (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hC : 0 < C)
    (hb : 0 < b) (ht : τ ≤ radiusTime a C b) : (τ/C)^γ a ≤ b := by
  have h : τ/C ≤ b^(2*(a-1)/(3-a)) := (div_le_iff₀' hC).mpr ht
  exact (rpow_le_rpow (div_nonneg hτ.le hC.le) h (gamma_pos ha).le).trans_eq
    (radius_power ha hb)

def earlyCost (μ : SPDE.State) (a τ d : ℝ) :=
  (1+mass μ/√(2*π*τ))/d^(1+q a (Lambda a))

lemma earlyCost_pos (μ : SPDE.State) (a : ℝ) (hτ : 0 < τ) (hd : 0 < d) :
    0 < earlyCost μ a τ d := by
  have h := mass_nn μ
  unfold earlyCost
  positivity

theorem early_bound (H : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hτ : 0 < τ) (hd : 0 < d) (hs : τ ≤ s) (hb : d ≤ b)
    (hη : 0 < η) (hh : 0 < h) (hc : 0 < c) (x y) :
    JointBound P X a c (earlyCost μ a τ d) s h b x (fun w => M η y (X s w)) := by
  have hp := hd.trans_le hb
  have hr := mul_pos hc hh
  have hi := H.eval_integrable (hτ.le.trans hs) (heatTest_data hη y)
  have hj := H.eval_integrable (hτ.le.trans hs) (heatTest_data hr x)
  refine ⟨avg_integrable (hi.div_const b) hj (fun w => div_nonneg (M_nn hη _ _) hp.le)
    (fun w => M_nn hr _ _),?_⟩
  obtain ⟨_,_,hk⟩ := H.heat_first_moment ha hτ hd
  obtain ⟨h₁,h₂,h₃,_⟩ := hk s hs b hb η hη _ hr x y
  refine ((h₁.trans_eq h₂).trans h₃).trans ?_
  have hq := (rates ha).2.2.1
  have hm := mass_nn μ
  have hv := rpow_le_rpow hd.le hb (show 0 ≤ 1+q a (Lambda a) by positivity)
  apply le_trans (b := earlyCost μ a τ d * d^(1+q a (Lambda a))) ?_
    (mul_le_mul_of_nonneg_left hv (earlyCost_pos μ a hτ hd).le)
  rw [earlyCost,div_mul_cancel₀ _ (rpow_pos_of_pos hd _).ne']
  exact le_add_of_nonneg_left zero_le_one

end Details

end Manuscript

#print axioms Manuscript.Details.time_floor
#print axioms Manuscript.Details.earlyCost
#print axioms Manuscript.Details.earlyCost_pos
#print axioms Manuscript.Details.early_bound

