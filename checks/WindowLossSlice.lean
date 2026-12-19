import checks.WindowLoss

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The backward weight controls the loss on every active subinterval,
even after inserting a further localization. -/
variable {j : ℝ → ℝ} {u : ℝ}

def lossRateAt (a C b L u : ℝ) (j : ℝ → ℝ) (v : ℝ) :=
  consume j v * windowKernel a C b L (u-v) / price a b

lemma loss_eq (a C b l L T j u) :
    loss a C b l L T j u = ∫ v in Ioc (l/2) T, lossRateAt a C b L u j v := by
  unfold lossRateAt loss translated
  rw [integral_div]

lemma lossRateAt_nn (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hn : 0 ≤ j v) (L u) : 0 ≤ lossRateAt a C b L u j v :=
  div_nonneg (mul_nonneg (add_nonneg zero_le_one hn)
    (kernel_range ha hc (zero_lt_one.trans hb) L _).1) (price_pos hb a).le

lemma lossRateAt_int (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hi : IntegrableOn j (Ioc s t)) (L u) :
    IntegrableOn (lossRateAt a C b L u j) (Ioc s t) := by
  have h₁ := consumed_int hi
  have hm : Measurable (fun v => windowKernel a C b L (u-v)) :=
    (kernel_meas _ _ _ _).comp (measurable_const.sub measurable_id)
  apply Integrable.div_const
  refine h₁.norm.mono' (h₁.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with v
  have hp := kernel_range ha hc (zero_lt_one.trans hb) L (u-v)
  change ‖consume j v * _‖ ≤ ‖consume j v‖
  rw [norm_mul,Real.norm_of_nonneg hp.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hp.2

lemma loss_slice (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hi : IntegrableOn j (Ioc (l/2) T))
    (hn : ∀ᵐ t ∂volume.restrict (Ioc (l/2) T), 0 ≤ j t)
    (hu : l/2+L ≤ u) (ht : t ≤ T) :
    (∫ v in Ioc (u-L) t, lossRateAt a C b L u j v) ≤ loss a C b l L T j u := by
  rw [loss_eq]
  exact setIntegral_mono_set (lossRateAt_int ha hc hb hi L u)
    (hn.mono fun _ hv => lossRateAt_nn ha hc hb hv L u)
    (Eventually.of_forall fun _ h => Ioc_subset_Ioc (by linarith) ht h)

lemma loss_local (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hi : IntegrableOn j (Ioc (l/2) T))
    (hn : ∀ᵐ t ∂volume.restrict (Ioc (l/2) T), 0 ≤ j t)
    (hu : l/2+L ≤ u) (ht : t ≤ T) (hg : IntegrableOn g (Ioc (u-L) t))
    (hm : ∀ᵐ v ∂volume.restrict (Ioc (u-L) t), -lossRateAt a C b L u j v ≤ g v) :
    -(loss a C b l L T j u) ≤ ∫ v in Ioc (u-L) t, g v := by
  have hs : Ioc (u-L) t ⊆ Ioc (l/2) T := Ioc_subset_Ioc (by linarith) ht
  have hf := (lossRateAt_int ha hc hb hi L u).mono_set hs
  refine (neg_le_neg (loss_slice ha hc hb hi hn hu ht)).trans ?_
  rw [← integral_neg]
  exact integral_mono_ae hf.neg hg hm

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.loss_eq
#print axioms StableHeat.Growth.Sampling.lossRateAt_int
#print axioms StableHeat.Growth.Sampling.loss_slice
#print axioms StableHeat.Growth.Sampling.loss_local

