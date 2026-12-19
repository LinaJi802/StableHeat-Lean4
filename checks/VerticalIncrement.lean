import checks.VerticalDerivatives

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

def verticalError (b D t : ℝ) :=
  smoothAbs (b+2*t) D-smoothAbs b D-deriv (fun u => smoothAbs u D) b*(2*t)

lemma vertical_eq (hb : 0 < b) (D t : ℝ) :
    verticalError b D t = slack D b D (b+2*t) := by
  have h := slack_inc D b 0 (2*t)
  rw [add_zero] at h
  rw [verticalError,(smooth_b hb D).deriv,h,proj,smoothAbs,smoothAbs]
  ring

theorem vertical_estimate (hb : 0 < b) (D : ℝ) (ht : 0 ≤ t) :
    0 ≤ verticalError b D t ∧ verticalError b D t ≤ 8*min t (t^2/b) := by
  rw [vertical_eq hb]
  refine ⟨slack_nn _ _ _ _,(vertical D hb (show 0 ≤ 2*t by positivity)).trans ?_⟩
  rw [cost,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  apply le_min
  · linarith only [ht,min_le_right ((2*t)^2/b) (2*t)]
  have h := min_le_left ((2*t)^2/b) (2*t)
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)

theorem vertical_charge (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (D : ℝ) (hx : 0 ≤ x) :
    Budget (nu a) (fun l => verticalError b D (x*l)) (8*costConstant a*x^a*b^(1-a)) := by
  have hh := cost_budget ha hb hx
  have he : Budget (nu a) (fun l => cost b (x*l)) (costConstant a*x^a*b^(1-a)) :=
    ⟨hh.nn,hh.int,(levy_cost_exact ha hb hx).le⟩
  rw [mul_assoc 8,mul_assoc 8]
  refine (he.scale (by norm_num : (0:ℝ) ≤ 8)).mono
    (by unfold verticalError smoothAbs N; fun_prop) ?_ ?_
  · filter_upwards [Levy.ae_pos a] with l hl
    exact (vertical_estimate hb D (mul_nonneg hx hl.le)).1
  filter_upwards [Levy.ae_pos a] with l hl
  simpa only [cost,min_comm] using (vertical_estimate hb D (mul_nonneg hx hl.le)).2

end Details

end Manuscript

#print axioms Manuscript.Details.vertical_eq
#print axioms Manuscript.Details.vertical_estimate
#print axioms Manuscript.Details.vertical_charge

