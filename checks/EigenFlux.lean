import checks.GaussianProfiles

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}

def flux (E : Geometric.Ground a) (x : ℝ) := weight x * E.dunit x
def fluxD (E : Geometric.Ground a) (x : ℝ) := 2*(W a x-Lambda a)*G E x
def fluxBound (a : ℝ) := 2*(W a 0+Lambda a)

lemma density_integrable (E : Geometric.Ground a) : Integrable (G E) volume :=
  Form.gaussian_integrable.mp (E.unit_mem.f_mem.integrable (by norm_num))

lemma flux_integrable (E : Geometric.Ground a) : Integrable (flux E) volume :=
  Form.gaussian_integrable.mp (E.unit_mem.v_mem.integrable (by norm_num))

lemma flux_actual (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) :
    flux E x = exp (-(x^2)/2) * deriv E.unit x := by
  rw [(E.unit_classical (p_bounds ha).2 x).1.deriv]
  rfl

lemma flux_derivative (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) :
    HasDerivAt (flux E) (fluxD E x) x := by
  apply ((weight_deriv x).mul (E.unit_classical (p_bounds ha).2 x).2).congr_deriv
  unfold fluxD G
  ring

lemma fluxBound_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < fluxBound a := by
  have hW := (abs_nonneg _).trans ((p_bounds ha).1.bound 0)
  have hl := (gamma_pos ha).trans (Lambda_bounds ha).1
  unfold fluxBound
  positivity

lemma fluxD_bound (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) :
    |fluxD E x| ≤ fluxBound a*G E x := by
  have hl := (gamma_pos ha).trans (Lambda_bounds ha).1
  rw [fluxD,abs_mul,abs_of_pos (G_pos E x),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (G_pos E x).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply (abs_sub _ _).trans
  rw [abs_of_pos hl]
  exact add_le_add_left ((p_bounds ha).1.bound x) _

theorem fluxD_integrable (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    Integrable (fluxD E) volume := by
  have hc : Continuous (fluxD E) := (continuous_const.mul
    ((p_bounds ha).1.continuous.sub continuous_const)).mul (G_cont E)
  apply ((density_integrable E).const_mul (fluxBound a)).mono'
    hc.aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact fluxD_bound ha E x

theorem flux_limit (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    Tendsto (flux E) atTop (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => flux_derivative ha E x) (fluxD_integrable ha E).integrableOn
      (flux_integrable E).integrableOn

end Details

end Manuscript

#print axioms Manuscript.Details.flux_actual
#print axioms Manuscript.Details.flux_integrable
#print axioms Manuscript.Details.flux_derivative
#print axioms Manuscript.Details.fluxD_bound
#print axioms Manuscript.Details.fluxD_integrable
#print axioms Manuscript.Details.flux_limit

