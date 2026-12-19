import StableHeat.Bands.Windows

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}

def damped (b : ℝ) (U : Ω → ℝ) (w : Ω) := exp (-(U w / b)) * U w

lemma damped_window (hb : 0 < b) (hr : Measurable R) (hn : ∀ w, 0 ≤ R w)
    (hi : Integrable (damped b R) P) :
    P.real (band R b) ≤ 2*exp 1/b * ∫ w, damped b R w ∂P := by
  refine (large_window (Q := 0) (C := (∫ w, damped b R w ∂P) / b)
    hb hr hn hi ?_).trans_eq ?_
  · rw [add_zero,rpow_one,div_mul_cancel₀ _ hb.ne']
    exact le_rfl
  rw [rpow_zero,exp_neg,div_inv_eq_mul]
  ring

omit m in
lemma damped_mono (hb : 0 < b) (hu : ∀ w, 0 ≤ U w) (hv : ∀ w, 0 ≤ V w)
    (hR : R ∈ ({U,V,U+V} : Set (Ω → ℝ))) (w) :
    0 ≤ damped b R w ∧ damped b R w ≤ damped b U w + damped b V w := by
  have h₁ := mul_nonneg (exp_pos (-(U w / b))).le (hu w)
  have h₂ := mul_nonneg (exp_pos (-(V w / b))).le (hv w)
  simp only [mem_insert_iff,mem_singleton_iff] at hR
  rcases hR with rfl|rfl|rfl
  · exact ⟨h₁,le_add_of_nonneg_right h₂⟩
  · exact ⟨h₂,le_add_of_nonneg_left h₁⟩
  simp only [damped,Pi.add_apply]
  refine ⟨mul_nonneg (exp_pos _).le (add_nonneg (hu _) (hv _)),?_⟩
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right (le_add_of_nonneg_right (hv _)) hb.le))) (hu _))
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right (le_add_of_nonneg_left (hu _)) hb.le))) (hv _))

omit [IsProbabilityMeasure P] in
lemma damped_sum (hb : 0 < b) (hr : Measurable R)
    (hu : ∀ w, 0 ≤ U w) (hv : ∀ w, 0 ≤ V w)
    (hR : R ∈ ({U,V,U+V} : Set (Ω → ℝ)))
    (hi : Integrable (damped b U) P) (hj : Integrable (damped b V) P) :
    Integrable (damped b R) P ∧
    (∫ w, damped b R w ∂P) ≤ (∫ w, damped b U w ∂P) + ∫ w, damped b V w ∂P := by
  have hh := damped_mono hb hu hv hR
  have ht : Integrable (damped b R) P := by
    refine (hi.add hj).mono' (show Measurable (damped b R) by
      unfold damped; fun_prop).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hh w).1]
    exact (hh w).2
  exact ⟨ht,(integral_mono ht (hi.add hj) (fun w => (hh w).2)).trans_eq
    (integral_add hi hj)⟩

end Details

end Manuscript

#print axioms Manuscript.Details.damped_window
#print axioms Manuscript.Details.damped_mono
#print axioms Manuscript.Details.damped_sum

