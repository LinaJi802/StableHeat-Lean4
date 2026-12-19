import checks.OffsetRemainder
import StableHeat.End.Initial

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

lemma income_estimate (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hf : atTime P X u s) (hg : atTime P Y v s) (hh : 0 < h) (x) (he : 0 ≤ ε) :
    |income q ε P a u v s h x| ≤ 320*Both.cap a*heatPow a h *
      (fixedPart q a + linearPart q a * (2*M (s+h) x μ)) := by
  have hi := (heat_budget hx hh hs x).int
  have hj := (heat_budget hy hh hs x).int
  have hk : Integrable (amount X Y s h x) P := hi.add hj
  have hw : Integrable (fun ω => fixedPart q a + linearPart q a * amount X Y s h x ω) P :=
    (integrable_const _).add (hk.const_mul _)
  rw [← Real.norm_eq_abs,income]
  refine (norm_integral_le_of_norm_le (hw.const_mul (320*Both.cap a*heatPow a h)) ?_).trans_eq ?_
  · filter_upwards [hf,hg] with ω hu hv
    have hi' := jumpAt_bound q ha hh hu.slice hv.slice x he
    have heq : A h x (u s ω) (v s ω) = amount X Y s h x ω := A_eval hu hv _ _
    rw [heq] at hi'
    exact hi'
  · rw [integral_const_mul,integral_add (integrable_const _) (hk.const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    unfold amount
    rw [integral_add hi hj,mean_heat hx ha hs hh,mean_heat hy ha hs hh,two_mul]

def priceCap (a T : ℝ) (μ : State) :=
  320*Both.cap a * (fixedPart q a * size T + linearPart q a * (2*mass μ))

theorem price_estimate (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hf : atTime P X u s) (hg : atTime P Y v s)
    (hh : 0 < h) (ht : s+h ≤ T+1) (he : 0 ≤ ε) :
    |shiftPrice q ε T P a u v s h| ≤ priceCap q a T μ * heatPow a h := by
  have hp := add_pos_of_nonneg_of_pos hs hh
  obtain ⟨h₁,h₂⟩ := state_slice hp μ
  have hb := slice_budget h₁ T (s+h)
  rw [h₂] at hb
  have hi := (ratio_budget ⟨hp.le,ht⟩).scale (fixedPart_pos q a).le
  have hj := (hb.scale (by norm_num : (0:ℝ) ≤ 2)).scale (linearPart_pos q a).le
  have hb' := (hi.add hj).scale (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 320)
    (Both.cap_pos a).le) (heatPow_pos a hh).le)
  rw [← Real.norm_eq_abs,shiftPrice]
  refine (norm_integral_le_of_norm_le hb'.int ?_).trans (hb'.le.trans_eq ?_)
  · filter_upwards with x
    rw [weightedIncome,Real.norm_eq_abs,abs_mul,abs_of_pos (ratio_pos _ _ _)]
    refine (mul_le_mul_of_nonneg_left (income_estimate q hx hy ha hs hf hg hh x he)
      (ratio_pos T (s+h) x).le).trans_eq ?_
    ring
  · unfold priceCap; ring

end StableHeat.Physical

#print axioms StableHeat.Physical.income_estimate
#print axioms StableHeat.Physical.price_estimate

