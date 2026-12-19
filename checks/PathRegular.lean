import checks.TerminalControl

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

lemma solution_integrable (H : Regime s T V) (h : Killed s T V u)
    (he : u s = incoming a s F) (ht : t ∈ Icc s T) : Integrable (u t) := by
  have hs := H.hs
  have hp := hs.trans_le ht.1
  let c := s^(-Lambda a)*‖F‖
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : Data (fun y => K s (y-0)) := ⟨K_bb hs _,fun _ => (K_pos hs _).le⟩
  have hh (y) : |u s y| ≤ c * K s (y-0) := by
    rw [he,incoming,abs_mul,abs_of_pos (mul_pos (rpow_pos_of_pos hs _) (K_pos hs _)),
      sub_zero,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show |F (y/√s)| ≤ ‖F‖ by simpa using F.norm_coe_le_norm _) (by positivity))
      (K_pos hs _).le
  have hq := signed_upper (h.restrict le_rfl ht.2) hs ht.1 (H.rate.restrict le_rfl ht.2)
    (ha.scale hc) hh
  refine ((K_integrable hp 0).const_mul c).mono' (h.seg.bb _ ht).meas.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  simpa only [P_scale,P_K (sub_nonneg.mpr ht.1) hs,sub_add_cancel] using hq y

lemma solution_continuous (H : Regime s T V) (hst : s < T) (h : Killed s T V u)
    (he : u s = incoming a s F) : Continuous (u T) := by
  obtain ⟨A,hA,ha⟩ := H.rate.bound
  obtain ⟨B,_,hb⟩ := h.seg.bound
  have hh (t) (ht : t ∈ Icc s T) (y) : |-(V t y * u t y)| ≤ A*B := by
    rw [abs_neg,abs_mul,abs_of_nonneg (H.rate.nn t ht _)]
    exact mul_le_mul (ha t ht y) (hb t ht y) (abs_nonneg _) hA
  exact continuous_iff_continuousAt.mpr fun x =>
    joint h.seg hh (fun _ => solution_integrable H h he)
      ⟨hst,le_rfl⟩ tendsto_const_nhds (.of_forall fun _ => ⟨hst.le,le_rfl⟩) tendsto_id

end StableHeat.Gap

#print axioms StableHeat.Gap.solution_integrable
#print axioms StableHeat.Gap.solution_continuous

