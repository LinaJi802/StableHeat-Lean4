import checks.SpectrumByEnergy

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
lemma P_bb (hf : BB f) (t) : BB (P t f) := by
  obtain ⟨C,h⟩ := hf.bound
  exact ⟨P_meas hf.meas _,C,P_bound h t⟩

lemma gradient_bb (hf : BB f) (ht : 0 < t) : BB (gradient t f) := by
  obtain ⟨C,h⟩ := hf.bound
  exact ⟨(heat_gradient hf ht).2.measurable,weightBound C t,gradient_bound h _⟩

lemma time_slope (hf : BB f) (hg : BB g) (hd : ∀ z, HasDerivAt f (g z) z)
    (ht : 0 < t) (x) :
    HasDerivAt (fun s => P s f x) (1/2 * gradient t g x) t := by
  obtain ⟨B,hb⟩ := hg.bound
  have hB := (abs_nonneg _).trans (hb 0)
  let C := 1/(2*√(t/2))
  let A := fun s y => 1/(2*√s) * (y * g (x+√s*y))
  have hn : Ioi (t/2) ∈ 𝓝 t := lt_mem_nhds (half_lt_self ht)
  have he : (∫ y, A t y ∂m) = 1/2 * gradient t g x := by
    dsimp only [A]
    rw [integral_const_mul,gradient]
    ring
  rw [← he]
  have hm : Measurable (A t) :=
    measurable_const.mul (measurable_id.mul (hg.meas.comp (by fun_prop :
      Measurable (fun y => x + √t*y))))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
    (F := fun s y => f (x+√s*y)) (F' := A) hn
    (.of_forall fun s => (hf.integral s x).aestronglyMeasurable)
    (hf.integral t x) hm.aestronglyMeasurable (.of_forall fun y s hs => ?_)
    ((gaussian_id.abs.mul_const B).const_mul C) (.of_forall fun y s hs => ?_)).2
  · change t/2 < s at hs
    have hp := (half_pos ht).trans hs
    rw [Real.norm_eq_abs]
    unfold A
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 1/(2*√s) by positivity),abs_mul]
    exact mul_le_mul (show 1/(2*√s) ≤ C by unfold C; gcongr)
      (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)) (by positivity)
      (by unfold C; positivity)
  · change t/2 < s at hs
    have hp := (half_pos ht).trans hs
    have h := (hd (x+√s*y)).comp s (((Real.hasDerivAt_sqrt hp.ne').mul_const y).const_add x)
    simpa only [Function.comp_def,A,mul_comm,mul_left_comm,mul_assoc] using h

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.P_bb
#print axioms Manuscript.LinearEstimate.gradient_bb
#print axioms Manuscript.LinearEstimate.time_slope

