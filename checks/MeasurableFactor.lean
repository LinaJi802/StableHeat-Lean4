import checks.Propagation
import checks.SeriesDerivative

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

lemma Segment.ac_scale (hu : Segment s T u F) (hst : s ≤ T)
    (hf : AbsolutelyContinuousOnInterval f s T)
    (hg : ∀ᵐ r ∂volume.restrict (Ioo s T), HasDerivAt f (g r) r) :
    Segment s T (fun r y => f r * u r y)
      (fun r y => g r * u r y + f r * F r y) := by
  refine ⟨fun _ hr => (hu.bb _ hr).scale _,?_,
    fun _ hr => ((hu.bb _ hr).scale _).add ((hu.source _ hr).scale _),?_,?_⟩
  · obtain ⟨C,hC,hc⟩ := hu.bound
    have hh := hf.continuousOn
    rw [uIcc_of_le hst] at hh
    obtain ⟨B,hB,hB'⟩ := bound_on hh
    refine ⟨B*C,mul_nonneg hB hC,fun r hr x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hB' _ hr) (hc _ hr x) (abs_nonneg _) hB
  · intro b t hb hbt ht x
    have hs : uIcc b t ⊆ uIcc s T := by
      rw [uIcc_of_le hbt,uIcc_of_le hst]
      exact Icc_subset_Icc hb ht
    apply ((hf.mono hs).fun_mul (hu.ac hb hbt ht x)).congr
    exact fun _ _ => (P_scale _ _ _ _).symm
  · intro b t hb hbt ht x
    have hd := hg.filter_mono (ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo hb ht)))
    filter_upwards [hu.diff hb hbt ht x,hd,ae_restrict_mem measurableSet_Ioo] with r hr he hm
    have hp := Icc_subset_Icc hb ht (Ioo_subset_Icc_self hm)
    apply ((he.mul hr).congr_of_eventuallyEq ?_).congr_deriv
    · rw [back,back,back,P_add ((hu.bb _ hp).scale _) ((hu.source _ hp).scale _),P_scale,P_scale]
    · exact .of_forall fun z => P_scale _ _ _ _

lemma absolute_exp (hf : AbsolutelyContinuousOnInterval f s T) :
    AbsolutelyContinuousOnInterval (fun t => exp (f t)) s T := by
  obtain ⟨D,hd⟩ := (isCompact_uIcc.image_of_continuousOn hf.continuousOn).bddAbove
  obtain ⟨C,hc⟩ := (isCompact_uIcc.image_of_continuousOn hf.continuousOn).bddBelow
  obtain ⟨k,hk⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc C D) isCompact_Icc
  exact hk.comp_absolutelyContinuousOnInterval
    (fun t ht => ⟨hc (mem_image_of_mem _ ht),hd (mem_image_of_mem _ ht)⟩) hf

end StableHeat.Mix

#print axioms StableHeat.Mix.Segment.ac_scale
#print axioms StableHeat.Mix.absolute_exp

