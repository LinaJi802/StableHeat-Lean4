import checks.WindowPowers

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a s y b τ : ℝ} {μ : State} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}

def windowCost (μ : State) := mass μ / win

theorem window_cost (hX : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 < s) {h : ℝ} (hh : 0 < h) (hb : b ∈ Ioc (0:ℝ) (h^γ a)) (x : ℝ) :
    P.real {w | M h x (X s w) ∈ Ioc (b/2) b} ≤ windowCost μ*windowNorm a h b x s := by
  have hc := hX.window_chain ha hs.le hh hb.1 (low_pos a hh).le (low_mul hh hb.2)
    x (windowNorm a h b x s)
    (fun z => (le_abs_self _).trans (diff_bounded ha hh hb.1 hs x z))
  rw [windowCost,div_mul_eq_mul_div,le_div_iff₀ win_pos]
  exact hc.1.trans (hc.2.2.2.1.trans (hc.2.2.2.2.trans_eq (mul_comm _ _)))

theorem late_probability (hX : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hτ : 0 < τ) :
    ∃ B ≥ 0, ∃ C ≥ 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^γ a), ∀ x : ℝ,
    let W := logWidth a h b
    let t := waitTime h W
    let H := t+h
    let Y := h^ρ a (Lambda a) * W^(p a+ρ a (Lambda a))
    t ≤ s →
    P.real {w | M h x (X s w) ∈ Ioc (b/2) b} ≤ windowCost μ*windowNorm a h b x s ∧
    windowCost μ*windowNorm a h b x s ≤ B*W^p a*H^ρ a (Lambda a)*(s+h)^(-Lambda a-1/2) ∧
    B*W^p a*H^ρ a (Lambda a)*(s+h)^(-Lambda a-1/2) ≤ C*Y ∧
    C*Y = C*(h^ρ a (Lambda a)*W^(Lambda a+1/2)) := by
  obtain ⟨A,hA,he⟩ := window_propagate ha
  have hc : 0 ≤ windowCost μ := div_nonneg (mass_nn μ) win_pos.le
  let B := windowCost μ*A
  have hB : 0 ≤ B := mul_nonneg hc hA.le
  refine ⟨B,hB,B*(9^ρ a (Lambda a)*τ^(-Lambda a-1/2)),by positivity,?_⟩
  intro s hs h hh b hb x W t H Y ht
  refine ⟨window_cost hX ha (hτ.trans_le hs) hh hb x,?_,?_,
    congrArg (_ * ·) (width_power_eq a h W)⟩
  · exact (mul_le_mul_of_nonneg_left (he h hh b hb x s ht) hc).trans_eq
      (by unfold B; ring)
  · rw [mul_assoc B, mul_assoc B, mul_assoc B]
    exact mul_le_mul_of_nonneg_left
      (window_late ha hh (width_ge hb.1 hb.2) hτ hs (H := H) rfl) hB

theorem early_probability (P : Measure Ω) [IsProbabilityMeasure P] (X : SPDE.Path Ω)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hs : τ ≤ s) {h : ℝ}
    (hh : 0 < h) (hb : b ∈ Ioc (0:ℝ) (h^γ a)) (x : ℝ)
    (ht : s ≤ waitTime h (logWidth a h b)) :
    let W := logWidth a h b
    P.real {w | M h x (X s w) ∈ Ioc (b/2) b} ≤ 1 ∧
    1 ≤ (8/τ)^ρ a (Lambda a)*(h*W)^ρ a (Lambda a) ∧
    (8/τ)^ρ a (Lambda a)*(h*W)^ρ a (Lambda a) ≤
      (8/τ)^ρ a (Lambda a)*(h^ρ a (Lambda a)*W^(Lambda a+1/2)) :=
  ⟨measureReal_le_one,window_early ha hh (width_ge hb.1 hb.2) hτ (hs.trans ht)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.window_cost
#print axioms Manuscript.Details.late_probability
#print axioms Manuscript.Details.early_probability

