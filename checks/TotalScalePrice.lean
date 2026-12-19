import checks.LogScalePrice

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


theorem scalePrice_integral (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) :
    IntegrableOn (scalePrice a h) (Ioi 0) ∧
      (∫ s in Ioi 0, scalePrice a h s) = 1 + (θ a)⁻¹ := by
  obtain ⟨hi,he⟩ := short_cost ha hh le_rfl
  obtain ⟨hj,hf⟩ := long_cost ha hh le_rfl
  have hd : Disjoint (Ioc 0 h) (Ioi h) := disjoint_left.mpr (fun _ hs hg => (not_lt.mpr hs.2) hg)
  rw [← Ioc_union_Ioi_eq_Ioi hh.le]
  exact ⟨hi.union hj,by rw [setIntegral_union hd measurableSet_Ioi hi hj,he,hf,
    div_self hh.ne',one_rpow,one_div]⟩

lemma price_rate_on (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) : Rate (scalePrice a h) := by
  refine ⟨?_,fun _ ht => scalePrice_nn a hh ht,fun _ ht =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      ((scalePrice_integral ha hh).1.mono_set Ioc_subset_Ioi_self)⟩
  unfold scalePrice bStar
  fun_prop

lemma price_subset (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hs : S ⊆ Ioi (0:ℝ)) :
    0 ≤ (∫ s in S, scalePrice a h s) ∧ (∫ s in S, scalePrice a h s) ≤ 1 + (θ a)⁻¹ := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] scalePrice a h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact scalePrice_nn a hh ht
  obtain ⟨hi,he⟩ := scalePrice_integral ha hh
  exact ⟨integral_nonneg_of_ae (hn.filter_mono (ae_mono (Measure.restrict_mono_set _ hs))),
    (setIntegral_mono_set hi hn (Eventually.of_forall hs)).trans_eq he⟩

def removedPrice (a h C : ℝ) (S : Set ℝ) (t : ℝ) :=
  C * S.indicator (scalePrice a h) t

lemma removed_rate (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hc : 0 ≤ C)
    (hs : MeasurableSet S) : Rate (removedPrice a h C S) := by
  classical
  apply Rate.scale _ hc
  have hp := price_rate_on ha hh
  refine ⟨hp.meas.indicator hs,?_,?_⟩
  · intro t ht
    rw [indicator_apply]; split
    · exact hp.nn t ht
    exact le_rfl
  intro t ht
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr ((hp.set ht).indicator hs)

lemma removedPrice_integral (hs : MeasurableSet S) (hst : s ≤ t) :
    (∫ r in s..t, removedPrice a h C S r) = C * ∫ r in Ioc s t ∩ S, scalePrice a h r := by
  rw [intervalIntegral.integral_of_le hst]
  unfold removedPrice
  rw [integral_const_mul,setIntegral_indicator hs]

end StableHeat.Mix

#print axioms StableHeat.Mix.scalePrice_integral
#print axioms StableHeat.Mix.price_rate_on
#print axioms StableHeat.Mix.price_subset
#print axioms StableHeat.Mix.removed_rate
#print axioms StableHeat.Mix.removedPrice_integral

