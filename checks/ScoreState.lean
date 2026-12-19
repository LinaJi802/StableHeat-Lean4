import checks.SmoothedState

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

lemma composition_phi {f g : ℝ → ℝ} {R S : ℝ} (hf : DCap f t R) (hg : DCap g t S)
    (hh : 0 < f t+g t) :
    DCap (fun r => q.φ (f r-g r) (f r+g r)) t (2*(R+S)) := by
  have h₁ := hf.1.hasDerivAt
  have h₂ := hg.1.hasDerivAt
  have hd := (h₁.sub h₂).prodMk (h₁.add h₂)
  obtain ⟨hp,hq⟩ := true_gradient q (f t-g t) hh
  have he := hp.hasFDerivAt.comp_hasDerivAt t hd
  rw [hq] at he
  refine DCap.of_deriv he ?_
  rw [Real.norm_eq_abs]
  have hf' := hf.2
  have hg' := hg.2
  rw [Real.norm_eq_abs] at hf' hg'
  refine (q.grad_le _ _ _ hh.le).trans ?_
  simp only
  linarith only [abs_sub (deriv f t) (deriv g t),abs_add_le (deriv f t) (deriv g t),hf',hg']

def pairValue (μ η : State) (x r : ℝ) := q.φ (M r x μ - M r x η) (M r x μ + M r x η)

lemma score_state (μ η : State) (hh : 0 < h) (ht : h < t) (x) :
    DCap (pairValue q μ η x) t (2*speed h*(mass μ + mass η)) := by
  have hr := hh.trans ht
  rcases (add_nonneg (M_nn hr x μ) (M_nn hr x η)).eq_or_lt with hz|hp
  · obtain ⟨rfl,rfl⟩ := zero_pair_states hr hz.symm
    have he : pairValue q 0 0 x = fun _ => 0 := by
      ext r
      simp [pairValue,M,SPDE.eval]
    rw [he]
    exact DCap.of_deriv (hasDerivAt_const _ _) (by
      rw [norm_zero]; exact mul_nonneg (mul_nonneg zero_le_two (speed_pos hh).le)
        (add_nonneg (mass_nn _) (mass_nn _)))
  rw [show 2*speed h*(mass μ + mass η) = 2*(speed h*mass μ+speed h*mass η) by ring]
  exact composition_phi q (smoothed_state hh ht x μ) (smoothed_state hh ht x η) hp

end Details

end Manuscript

#print axioms Manuscript.Details.composition_phi
#print axioms Manuscript.Details.score_state

