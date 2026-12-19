import checks.JensenFormula

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

/-- Strong L¹ convergence on nonnegative integrable slices. The heat
operator preserves mass. Apply dominated convergence to the common part. -/
theorem av_L1 (hf : Slice f) :
    Tendsto (fun h => ∫ x, |av h x f - f x|) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h => ∫ x, min (av h x f) (f x))
      (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hf.int ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ((av_slice hf hh).meas.min hf.meas).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (av_nn hh hf.nn x) (hf.nn _))]
      exact min_le_right _ _
    filter_upwards [ae_P_limit hf.int hf.meas] with x hx
    have hc : Tendsto (fun h => av h x f) (𝓝[>] 0) (𝓝 (f x)) := by
      apply hx.congr'
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact (av_eq hf.meas hh x).symm
    simpa using hc.min (tendsto_const_nhds (x:=f x))
  have hu := (tendsto_const_nhds (x:=(∫ x, f x) + ∫ x, f x)).sub (ht.const_mul 2)
  rw [two_mul (∫ x, f x),sub_self] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hi := (av_slice hf hh).int
  have hm : Integrable (fun x => min (av h x f) (f x)) :=
    hf.int.mono' ((av_slice hf hh).meas.min hf.meas).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (av_nn hh hf.nn x) (hf.nn _))]
        exact min_le_right _ _)
  have hsum : Integrable (fun x => av h x f + f x) := hi.add hf.int
  conv_lhs => lhs; lhs; rw [← av_int hf hh]
  rw [← integral_const_mul,← integral_add hi hf.int,
    ← integral_sub hsum (hm.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with x
  change av h x f + f x - 2 * min (av h x f) (f x) = _
  rcases le_total (av h x f) (f x) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

end StableHeat.Physical

#print axioms StableHeat.Physical.av_L1

