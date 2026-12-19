import checks.WeightDerivative
import StableHeat.SPDE.Generator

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
open Physical

lemma weight_smooth : SPDE.Smooth SPDE.ψ := by
  refine ⟨?_,1,zero_le_one,fun x => ?_⟩
  · unfold SPDE.ψ
    exact (((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x => by
      change (1:ℝ)+x^2 ≠ 0
      positivity)).neg).exp
  have h₁ := ψ_pos x
  have h₂ := ψ_le x
  refine ⟨(abs_of_pos h₁).trans_le h₂,?_,(curvature_bound x).2.trans h₂⟩
  rw [(weight_deriv x).deriv,abs_mul,abs_neg,abs_of_pos h₁]
  refine (mul_le_of_le_one_left h₁.le ?_).trans h₂
  exact abs_le.mpr ⟨by nlinarith only [direction_le x,sq_nonneg (direction x + 1)],
    by nlinarith only [direction_le x,sq_nonneg (direction x - 1)]⟩

def heatedWeight (x h : ℝ) := exp (-h/2) * Heat.P h SPDE.ψ x

def weightRate (x h : ℝ) :=
  1/2 * exp (-h/2) * Heat.P h (lap SPDE.ψ - SPDE.ψ) x

theorem heated_deriv (hh : 0 < h) (x) : HasDerivAt (heatedWeight x) (weightRate x h) h ∧
    weightRate x h ≤ 0 := by
  have hs := weight_smooth
  have he : HasDerivAt (fun t : ℝ => exp (-t/2)) (exp (-h/2)*(-1/2)) h :=
    ((hasDerivAt_id' h).neg.div_const (2:ℝ)).exp
  have hu : Heat.P h (lap SPDE.ψ - SPDE.ψ) x =
      Heat.P h (lap SPDE.ψ) x - Heat.P h SPDE.ψ x := P_sub hs.lap_bb hs.bb h x
  have hh' : ∀ z, lap SPDE.ψ z ≤ SPDE.ψ z :=
    fun z => (le_abs_self _).trans (curvature_bound z).2
  constructor
  · refine (he.mul (hs.heat_deriv hh x)).congr_deriv ?_
    rw [weightRate,hu]
    ring
  rw [weightRate,hu]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (P_mono hs.lap_bb hs.bb hh' _ _))

theorem sharp_heat_weight (hh : 0 ≤ h) (x : ℝ) :
    Heat.P h SPDE.ψ x ≤ exp (h/2) * SPDE.ψ x := by
  have hc : Continuous (heatedWeight x) :=
    (show Continuous (fun t : ℝ => exp (-t/2)) by fun_prop).mul (P_time ψ_bb ψ_cont x)
  have hi : AntitoneOn (heatedWeight x) (Ici (0:ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := weightRate x)
      (convex_Ici _) hc.continuousOn ?_ ?_
    · rw [interior_Ici]
      exact fun _ hr => (heated_deriv hr x).1.hasDerivWithinAt
    rw [interior_Ici]
    exact fun _ hr => (heated_deriv hr x).2
  have he := hi (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
  simp only [heatedWeight,neg_zero,zero_div,exp_zero,one_mul,P_zero,neg_div,exp_neg] at he
  exact (inv_mul_le_iff₀ (exp_pos _)).mp he

end Details

end Manuscript

#print axioms Manuscript.Details.weight_smooth
#print axioms Manuscript.Details.heated_deriv
#print axioms Manuscript.Details.sharp_heat_weight

