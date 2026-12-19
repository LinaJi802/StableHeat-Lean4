import checks.MobilePaths

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {j H : ℝ → ℝ} {u : ℝ}

lemma RelativeBounds.integral (h : RelativeBounds a C b l L T u j H g)
    (hc : 0 < C) (hb : 1 < b) (hu : l/2+L ≤ u)
    (hm : AEStronglyMeasurable H (volume.restrict (Ioc (u-L) (min u T))))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc (u-L) (min u T))))
    (hn : ∀ᵐ v ∂volume.restrict (Ioc (u-L) (min u T)), g v ≤ 0) :
    IntegrableOn (productDrift a C b u (u-L) j H g) (Ioc (u-L) (min u T)) := by
  have hs : Ioc (u-L) (min u T) ⊆ Ioc (l/2) T :=
    Ioc_subset_Ioc (by linarith) (min_le_right _ _)
  have hj := h.nn.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))
  have hv : ∀ᵐ v ∂volume.restrict (Ioc (u-L) (min u T)), H v ∈ Icc 0 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => h.values _ (Ioc_subset_Icc_self hx)
  refine product_int a hc hb (min_le_left _ _) (h.costs.mono_set hs) hj ?_ hm hv
  have ht : ContinuousOn (fun v => lossRate a C b (u-v)) (Icc (u-L) (min u T)) :=
    (loss_cont hc (zero_lt_one.trans hb) a).comp
      (continuous_const.sub continuous_id).continuousOn
      (fun _ he => sub_nonneg.mpr (he.2.trans (min_le_left _ _)))
  have hi : IntegrableOn (fun v => lossRate a C b (u-v)) (Ioc (u-L) (min u T)) :=
    ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine hi.abs.mono' hg ?_
  filter_upwards [hn,hv,h.drift] with v hz hv' hd
  rw [Real.norm_eq_abs,abs_of_nonpos hz]
  refine le_trans (b := lossRate a C b (u-v)*H v) (by linarith only [hd]) ?_
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hv'.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hv'.2)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.RelativeBounds.integral

