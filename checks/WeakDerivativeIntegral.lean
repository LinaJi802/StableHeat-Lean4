import checks.CutoffDerivativeLemma

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
lemma bounded_factor_limit {p : ℕ → ℝ → ℝ} {B c : ℝ} (hf : Integrable f)
    (hm : ∀ n, Measurable (p n)) (hb : ∀ n x, |p n x| ≤ B)
    (hl : ∀ x, ∀ᶠ n in atTop, p n x = c) :
    Tendsto (fun n => ∫ x, p n x * f x) atTop (𝓝 (∫ x, c * f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => B * |f x|)
    (fun n => (hm n).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (hf.abs.const_mul B) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)
  exact tendsto_const_nhds.congr' ((hl x).mono fun n hn => congrArg (fun r => r * f x) hn.symm)

theorem weak_integral_zero (hf : Integrable f) (hv : Integrable v) (hd : Weak f v) :
    (∫ x, v x) = 0 := by
  obtain ⟨B,hb⟩ := screen_slope
  have h₀ := bounded_factor_limit (p := fun n => deriv (screen n)) (c := 0)
    hf (fun n => (contDiff_infty_iff_deriv.mp (screen_test n).1).2.continuous.measurable)
    hb (fun x => (screen_flat x).mono fun _ hn => hn.2)
  have h₁ := bounded_factor_limit (p := screen) (c := 1)
    hv (fun n => (screen_test n).1.continuous.measurable)
    screen_le (fun x => (screen_flat x).mono fun _ hn => hn.1)
  have he := tendsto_nhds_unique (h₀.congr' (f₂ := fun n => -(∫ x, screen n x * v x))
    (.of_forall fun n => hd _ (screen_test n).1 (screen_test n).2)) h₁.neg
  simpa using he.symm

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.bounded_factor_limit
#print axioms Manuscript.Sobolev.weak_integral_zero

