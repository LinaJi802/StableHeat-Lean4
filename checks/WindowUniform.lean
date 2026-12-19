import checks.ZeroAverage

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

def lateCost (a τ A : ℝ) (μ : SPDE.State) :=
  windowCost μ * A * (9^ρ a (Lambda a) * τ^(-Lambda a-1/2))

theorem window_uniform (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State) (hτ : 0 < τ) :
    ∃ C > 0, ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
      {X : SPDE.Path Ω} {v : SPDE.Density Ω},
      SPDE.Solution N μ X v →
      ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^γ a), ∀ x,
        P.real {w | M h x (X s w) ∈ Ioc (b/2) b} ≤
          C * (h^ρ a (Lambda a) * (1+log (h^γ a/b))^(Lambda a+1/2)) := by
  obtain ⟨A,hA,h⟩ := window_propagate ha
  let C := max (lateCost a τ A μ) ((8/τ)^ρ a (Lambda a))
  refine ⟨C,lt_max_of_lt_right (by positivity),?_⟩
  intro Ω m P hP ℱ N X v H s hs h' hh b hb x
  let W := logWidth a h' b
  have hw : 1 ≤ W := width_ge hb.1 hb.2
  have hp : 0 < W := zero_lt_one.trans_le hw
  have he : 0 ≤ h'^ρ a (Lambda a) * W^(Lambda a+1/2) := by positivity
  change _ ≤ C * (h'^ρ a (Lambda a)*W^(Lambda a+1/2))
  rcases le_total (waitTime h' W) s with ht|ht
  · let T := waitTime h' W + h'
    have hc : 0 ≤ windowCost μ := div_nonneg (mass_nn μ) win_pos.le
    have hi := window_cost H ha (hτ.trans_le hs) hh hb x
    have hj := hi.trans (mul_le_mul_of_nonneg_left (h _ hh b hb x s ht) hc)
    refine hj.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) he))
    unfold lateCost
    rw [← width_power_eq a h' W]
    refine le_trans (b:=windowCost μ*A*(W^p a*T^ρ a (Lambda a)*(s+h')^(-Lambda a-1/2)))
      (le_of_eq (by unfold T W;ring)) ?_
    rw [mul_assoc (windowCost μ * A)]
    exact mul_le_mul_of_nonneg_left (window_late ha hh hw hτ hs (H:=T) rfl)
      (mul_nonneg hc hA.le)
  obtain ⟨h₁,h₂,h₃⟩ := early_probability P X ha hτ hs hh hb x ht
  exact ((h₁.trans h₂).trans h₃).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)

end Details

end Manuscript

#print axioms Manuscript.Details.lateCost
#print axioms Manuscript.Details.window_uniform

