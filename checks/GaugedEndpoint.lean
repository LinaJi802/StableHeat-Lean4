import checks.LastUnit

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

lemma final_unit_estimate (ht : 0 < T) (he : t = T/exp 1)
    (h : Killed t T V u) (hr : RateOn t T V)
    (hf : MemLp (gauged a u t) 2 m) (z : ℝ) :
    exp (-(z^2)/2) * |gauged a u T z| ≤
      (exp (Lambda a)*mehlerC) * ‖hf.toLp _‖ := by
  obtain ⟨hp,hT,hq,hb,hl⟩ := last_unit ht he
  have hm := abs_data (h.seg.bb _ (left_mem_Icc.mpr hT.le))
  have hi : MemLp (renorm t (fun y => |u t y|)) 2 m := by
    have hm' := hf.const_mul (t^Lambda a)⁻¹
    have ee : (fun z => (t^Lambda a)⁻¹ * gauged a u t z) = state u t := by
      ext z
      rw [gauged,inv_mul_cancel_left₀ (rpow_pos_of_pos hp _).ne']
    rw [ee] at hm'
    rw [renorm_abs hp]
    simpa only [Real.norm_eq_abs] using! hm'.norm
  have en : ‖hf.toLp _‖ = t^Lambda a * ‖hi.toLp _‖ := by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,norm_ae hf.coeFn_toLp,norm_ae hi.coeFn_toLp,renorm_abs hp,normSq_abs,
        gauged_norm _ _ hp,power_two hp]
      exact le_rfl
  have hh := renorm_mono ht (signed_upper h hp hT.le hr hm (fun _ => le_rfl)) z
  rw [renorm_avg hp hT hm.meas,hq,hb] at hh
  have hc := (mul_le_mul_of_nonneg_left (hh.trans (le_abs_self _))
    (exp_pos (-(z^2)/2)).le).trans
      (mehler_version (renorm_meas hm.meas t) hi.coeFn_toLp z)
  rw [gauged,abs_mul,abs_of_pos (rpow_pos_of_pos ht _),mul_left_comm,en,hl]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

end StableHeat.Gap

#print axioms StableHeat.Gap.final_unit_estimate

