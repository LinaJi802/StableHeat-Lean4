import StableHeat.Heat.Layer

/-! Pointwise Gaussian differentiation for integrable densities. -/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Filter Topology Metric
variable {f : ℝ → ℝ} {x h r : ℝ}

namespace Layer

lemma avg_bound (hi : Integrable f) (ht : Tendsto (avg f x) (𝓝[>] 0) (𝓝 (f x))) :
    ∃ B, ∀ r > 0, |avg f x r| ≤ B := by
  have hs : ∀ᶠ r in 𝓝[>] 0, |avg f x r| < |f x| + 1 :=
    ht.abs.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨d,hd,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hd' : 0 < d := hd
  refine ⟨max (|f x|+1) ((2*d)⁻¹ * ∫ y, ‖f y‖),fun r hr => ?_⟩
  rcases lt_or_ge r d with hh | hh
  · exact (show |avg f x r| < |f x|+1 from hs ⟨hr,hh⟩).le.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rw [avg,setAverage_eq,volume_real_closedBall hr.le,smul_eq_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ (2*r)⁻¹ by positivity),← Real.norm_eq_abs]
  refine mul_le_mul (by gcongr) ?_ (norm_nonneg _) (by positivity)
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _))

lemma int_K (hi : Integrable f) (hh : 0 < h) (x) :
    Integrable (fun y => K h (y-x) * |f y|) := by
  have hz := Form.Z_pos
  refine (hi.abs.const_mul (Form.Z / √h)).mono'
    (((K_bb hh x).meas.aestronglyMeasurable).mul hi.abs.aestronglyMeasurable) ?_
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (K_pos hh _),abs_abs]
    exact mul_le_mul_of_nonneg_right (K_bound hh _) (abs_nonneg _)

lemma int_avg (hi : Integrable f) (hm : Measurable f) (hh : 0 < h) (x) :
    IntegrableOn (fun r => density r * avg f x (√h*r)) (Ioi 0) := by
  have hi' := (layer_integrable hh x hm (int_K hi hh x)).integral_prod_right
  refine (hi'.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact inner_ball hh x hr f

lemma sqrt_tendsto (hr : 0 < r) :
    Tendsto (fun h : ℝ => √h*r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [id_eq,sqrt_zero,zero_mul] using!
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).sqrt.mul_const r)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_pos (sqrt_pos_of_pos hz) hr

theorem point (hi : Integrable f) (hm : Measurable f)
    (ht : Tendsto (avg f x) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun h => P h f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨B,hb⟩ := avg_bound hi ht
  have hv : Tendsto (fun h => ∫ r in Ioi 0, density r * avg f x (√h*r)) (𝓝[>] 0)
      (𝓝 (∫ r in Ioi 0, density r * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => density r * B)
      ?_ ?_ (density_int.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (int_avg hi hm hh x).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hp : 0 < r := hr
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_nn hp.le)]
      exact mul_le_mul_of_nonneg_left (hb _ (mul_pos (sqrt_pos_of_pos hh) hp)) (density_nn hp.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (ht.comp (sqrt_tendsto hr)).const_mul _
  rw [integral_mul_const,density_total,one_mul] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (mixture hh x hm (int_K hi hh x)).symm.trans (P_density hm hh x).symm

end Layer

theorem ae_P_limit (hi : Integrable f) (hm : Measurable f) :
    ∀ᵐ x : ℝ ∂volume, Tendsto (fun h => P h f x) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average hi.locallyIntegrable]
    with x hx
  exact Layer.point hi hm (hx.comp (Besicovitch.tendsto_filterAt volume x))

end StableHeat.Heat
