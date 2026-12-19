import checks.MixedPointMass

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}

lemma data_restrict (hf : Data f) {S : Set ℝ} (hs : MeasurableSet S) :
    Data (S.indicator f) := by
  obtain ⟨B,hB⟩ := hf.bound
  refine ⟨⟨hf.meas.indicator hs,B,fun x => ?_⟩,fun x => indicator_nonneg (fun y _ => hf.nn y) x⟩
  by_cases h : x ∈ S
  · rw [indicator_of_mem h]
    exact hB x
  rw [indicator_of_notMem h,abs_zero]
  exact (abs_nonneg _).trans (hB x)

def cropped (f : ℝ → ℝ) (R : ℝ) := (Icc (-R) R).indicator f
def outside (f : ℝ → ℝ) (R : ℝ) := (Icc (-R) R)ᶜ.indicator f

lemma cropped_data (hf : Data f) (R) : Data (cropped f R) :=
  data_restrict hf measurableSet_Icc

lemma outside_data (hf : Data f) (R) : Data (outside f R) :=
  data_restrict hf measurableSet_Icc.compl

lemma cropped_integrable (hf : Data f) (R : ℝ) : Integrable (cropped f R) := by
  obtain ⟨B,hB⟩ := hf.bound
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact Integrable.of_bound hf.meas.aestronglyMeasurable B (ae_of_all _ fun x =>
    by rw [Real.norm_eq_abs]; exact hB x)

lemma cropped_add (f : ℝ → ℝ) (R : ℝ) :
    (fun t => cropped f R t + outside f R t) = f := by
  ext t
  unfold cropped outside
  by_cases ht : t ∈ Icc (-R) R <;> simp [ht]

theorem outside_limit (hf : Data f) (t x : ℝ) :
    Tendsto (fun R => P t (outside f R) x) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hf.bound
  have he : (∫ _ : ℝ, (0:ℝ) ∂Form.m) = 0 := by simp
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall (fun R => ((outside_data hf R).integral t x).aestronglyMeasurable))
    ?_ (integrable_const _) ?_
  · filter_upwards with R
    filter_upwards with y
    rw [Real.norm_eq_abs]
    unfold outside
    by_cases h : (x+√t*y) ∈ Icc (-R) R
    · simp only [indicator_of_notMem (notMem_compl_iff.mpr h),abs_zero]
      exact (abs_nonneg _).trans (hB x)
    rw [indicator_of_mem (mem_compl h)]
    exact hB _
  filter_upwards with y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |x+√t*y|] with R hR
  exact (indicator_of_notMem (s := (Icc (-R) R)ᶜ)
    (notMem_compl_iff.mpr (abs_le.mp hR)) f).symm

end Details

end Manuscript

#print axioms Manuscript.Details.data_restrict
#print axioms Manuscript.Details.cropped_data
#print axioms Manuscript.Details.outside_data
#print axioms Manuscript.Details.cropped_integrable
#print axioms Manuscript.Details.cropped_add
#print axioms Manuscript.Details.outside_limit

