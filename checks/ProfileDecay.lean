import checks.TrialStrip
import StableHeat.Form.Gaussian

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

variable (P : StableHeat.Profile a)

lemma D_nonpositive (hx : 0 < x) : P.D x ≤ 0 :=
  min_deriv_nonpos hx le_rfl (f := P.F)
    (fun _ hy => P.falling hy.1 hx.le hy.2) (P.dF x).hasDerivWithinAt

lemma trial_decay : Tendsto P.F atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := P.above (3/8) (by norm_num) (by norm_num)
  have he := tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : -(3/8:ℝ) < 0))
  have h := he.const_mul C
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun t => (P.pos t).le) hc

lemma profile_moment (n : ℕ) :
    IntegrableOn (fun x => x^n * P.F x) (Ioi 0) := by
  obtain ⟨C,_,hc⟩ := P.above (3/8) (by norm_num) (by norm_num)
  have hF : Continuous P.F := continuous_iff_continuousAt.mpr fun x => (P.dF x).continuousAt
  refine ((gaussian_moment n (d := 3/8) (by norm_num)).const_mul C).integrableOn.mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := pow_nonneg ((mem_Ioi.mp hx).le) n
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (P.pos _).le),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hc x) hp

lemma flux_integrable : IntegrableOn P.flux (Ioi 0) := by
  have hd := integrableOn_Ioi_deriv_of_nonpos (P.dF 0).continuousAt.continuousWithinAt
    (fun x _ => P.dF x) (fun _ hx => D_nonpositive P hx) (trial_decay P)
  have hi : IntegrableOn (fun x => x*P.F x) (Ioi 0) := by simpa using profile_moment P 1
  exact hd.add hi

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.D_nonpositive
#print axioms Manuscript.Enclosure.trial_decay
#print axioms Manuscript.Enclosure.profile_moment
#print axioms Manuscript.Enclosure.flux_integrable
