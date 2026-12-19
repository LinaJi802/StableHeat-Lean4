import checks.ProfileDecay

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

variable (P : StableHeat.Profile a)

lemma flux_endpoints : P.flux 0 = 0 ∧ Tendsto P.flux atTop (𝓝 0) := by
  have hF : IntegrableOn P.F (Ioi 0) := by simpa using profile_moment P 0
  have hw : Continuous P.w := continuous_iff_continuousAt.mpr fun x => (P.dw x).continuousAt
  have hi : IntegrableOn (fun x => 2*P.F x*(P.w x-γ a)) (Ioi 0) := by
    have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖P.w t‖ ≤ P.w 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs,abs_of_pos (P.w_pos x)]
      exact P.w_anti self_mem_Ici (mem_Ioi.mp hx).le (mem_Ioi.mp hx).le
    refine (((hF.bdd_mul hw.aestronglyMeasurable hb).sub
      (hF.const_mul (γ a))).const_mul 2).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  exact ⟨by simp [StableHeat.Profile.flux,P.flat],tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun x _ => P.dflux x) hi (flux_integrable P)⟩

lemma sign_switch (hx : 0 ≤ x) (ht : x ≤ t) (h : deriv P.flux x ≤ 0) :
    deriv P.flux t ≤ 0 := by
  rw [(P.dflux x).deriv] at h
  rw [(P.dflux t).deriv]
  have hh := nonpos_of_mul_nonpos_right h (mul_pos (by norm_num) (P.pos x))
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (by norm_num) (P.pos t)).le
    (sub_nonpos.mpr ((P.w_anti hx (hx.trans ht) ht).trans (sub_nonpos.mp hh)))

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.flux_endpoints
#print axioms Manuscript.Enclosure.sign_switch
