import checks.PositiveWeightedStrip

noncomputable section
namespace StableHeat.Balance
open Real Set Filter Topology MeasureTheory Growth
variable {H x : ℝ} {k D G J e f : ℝ → ℝ}

lemma right_origin {g : ℝ → ℝ} (hH : 0 < H) (hc : ContinuousOn g (uIcc 0 H)) :
    Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
  refine (hc 0 left_mem_uIcc).mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioc_mem_nhdsGT hH) (by rw [uIcc_of_le hH.le]; exact Ioc_subset_Icc_self)))

lemma lower_endpoint (hH : 0 < H) (hf : IntegrableOn f (Ioc 0 H)) :
    Tendsto (fun x => ∫ r in Ioc x H, f r) (𝓝[>] 0) (𝓝 (∫ r in Ioc 0 H, f r)) := by
  have h := right_origin hH (Scalar.primitive hf hH.le).ac.continuousOn
  simp only [Ioc_self,Measure.restrict_empty,integral_zero_measure] at h
  have h' := h.const_sub (∫ r in Ioc 0 H, f r)
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hH] with x hx
  exact sub_eq_iff_eq_add.mpr ((join hx.1.le hx.2
    (hf.mono_set (Ioc_subset_Ioc_right hx.2))
    (hf.mono_set (Ioc_subset_Ioc_left hx.1.le))).symm.trans (add_comm _ _))

/-- First integrate above a positive heat time, then pass that endpoint
to zero. No value of D at heat time zero is prescribed. -/
theorem Increment.weighted_by_limit (b : Increment D G J) (hx : H ∈ Ioc (0:ℝ) 1)
    (hn : ∀ r > 0, 0 ≤ k r) (hk : IntegrableOn k (Ioc 0 H)) (he : IntegrableOn e (Ioc 0 H))
    (hJ : ∀ h ∈ Ioc 0 H, J h ≤ k h*D h + e h) :
    (∫ r in Ioc 0 H, factor k r * G r) ≤
      -factor k H * D H + ∫ r in Ioc 0 H, factor k r * e r := by
  have hf := right_origin hx.1 (factor_scalar hx.1 hn hk).ac.continuousOn
  have hG := lower_endpoint hx.1 (factor_integrable hx.1 hn hk
    (b.input.mono_set (Ioc_subset_Ioc_right hx.2)))
  have hr := (((hf.mul b.limit).sub_const (factor k H * D H))).add
    (lower_endpoint hx.1 (factor_integrable hx.1 hn hk he))
  rw [mul_zero,zero_sub,← neg_mul] at hr
  exact le_of_tendsto_of_tendsto hG hr ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hx.1)).mono
    fun _ ht => b.weighted_between ht.1 ht.2 hx.2 hn hk he hJ)

end StableHeat.Balance

#print axioms StableHeat.Balance.right_origin
#print axioms StableHeat.Balance.lower_endpoint
#print axioms StableHeat.Balance.Increment.weighted_by_limit
