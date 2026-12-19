import checks.MovingWeight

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

lemma DCap.mono {f : ℝ → ℝ} (hf : DCap f t C) (hle : C ≤ B) : DCap f t B :=
  ⟨hf.1,hf.2.trans hle⟩

lemma DCap.product {f g : ℝ → ℝ} {R S : ℝ}
    (hf : DCap f t R) (hg : DCap g t S) (h₁ : |f t| ≤ C) (h₂ : |g t| ≤ B) :
    DCap (fun r => f r*g r) t (R*B+C*S) := by
  refine DCap.of_deriv (hf.1.hasDerivAt.mul hg.1.hasDerivAt) ?_
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_eq_abs (g t)]
    exact mul_le_mul hf.2 h₂ (abs_nonneg _) ((norm_nonneg _).trans hf.2)
  rw [norm_mul,Real.norm_eq_abs (f t)]
  exact mul_le_mul h₁ hg.2 (norm_nonneg _) ((abs_nonneg _).trans h₁)

lemma reward_slope (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (ht : h < t) (x) :
    DCap (fun r => reward q P X Y s r x) t (2*speed h*(2*mass μ)) := by
  let F := fun (r : ℝ) => endpoint q X Y s r x
  have hm (r) : Measurable (F r) :=
    mendpoint q hx hy hs measurable_const measurable_const measurable_id'
  have h₁ := mass_pair hx hy hs
  have hd := h₁.scale (mul_nonneg zero_le_two (speed_pos hh).le)
  have hi : Integrable (F t) P := by
    have hu := h₁.scale (div_nonneg Form.Z_pos.le (sqrt_nonneg h))
    refine hu.int.mono' (hm t).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (endpoint_nn _ _ _ _ _ _ _),mul_add]
    exact (endpoint_le q X Y s (hh.trans ht) x w).trans (add_le_add
      ((le_abs_self _).trans (bound_eval _ (heat_cap hh ht.le _)))
      ((le_abs_self _).trans (bound_eval _ (heat_cap hh ht.le _))))
  have hv := integrate_derivative (F := F) (Ioi_mem_nhds ht)
    (fun r _ => (hm r).aestronglyMeasurable) hi hd.int
    (ae_of_all _ (fun w r hr => score_state q (X s w) (Y s w) hh hr x))
  exact hv.2.2.mono hd.le

end Details

end Manuscript

#print axioms Manuscript.Details.DCap.mono
#print axioms Manuscript.Details.DCap.product
#print axioms Manuscript.Details.reward_slope

