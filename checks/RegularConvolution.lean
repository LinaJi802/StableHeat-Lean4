import checks.MarkWeighted

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}
variable {x y h c e C : ℝ} {B D : ℝ → ℝ → ℝ}

lemma weightedRoot_pred (a) (hu : SPDE.Predictable ℱ u) (hb : Measurable (uncurry B)) :
    SPDE.Predictable ℱ (weightedRoot a u B) := by
  let _ := SPDE.pred ℱ
  have hm := cutRoot_pred a hu
  unfold SPDE.Predictable at hm ⊢
  exact (hb.comp (((Cut.pred_time ℱ).comp measurable_fst).prodMk measurable_snd)).mul hm

open Cloud
lemma shot_extended (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (ht : 0 < t) (htT : t ≤ T) (x) :
    Poisson.IsIntegral (noise a) True 0 T (shot a d μ t x t ∘ project a)
      (centered a (shot a d μ t x t) ∘ project a) := by
  refine (shot_aware ha hd μ ht x).stochastic
    (Cut.reward_known _ _ _ _ _ (interiorK_meas t x)) le_rfl (ht.le.trans htT)
    (fun w p hp => Cut.reward_time _ _ _ _ _ _ _ p ?_) (fun _ => shot_nn _ _ _ _ _ _)
  exact fun h => hp ⟨h.1,h.2.trans htT⟩

variable [IsProbabilityMeasure P]

theorem regular_convolution (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (ht : 0 < t) (htT : t ≤ T) (x) :
    LocalIntegral R.toNoise 0 T
      (segmentField (weightedJump a d (R.field d μ) (interiorK t x)) 0 T)
      (fun w => R.field d μ t w x - M t x μ) := by
  have h := integral_pull R.sample_law R.sample_adapted R.same (shot_extended ha hd μ ht htT x)
  rw [← shot_segment (zero_lt_one.trans ha.1) hd.le μ x htT] at h
  have hm := ((weightedJump_known a d (R.field_pred d μ) (interiorK_meas t x)).segment 0 T).meas
  apply (h.localIntegral hm).congr
  filter_upwards [R.config_law.quasiMeasurePreserving.ae (shot_mild ha hd μ ht x)] with w hw
  change centered a (segmentField (weightedJump a d (Cut.density a d μ) (interiorK t x)) 0 T)
    (R.config w) = Cut.density a d μ t (R.config w) x - M t x μ
  rw [shot_segment (zero_lt_one.trans ha.1) hd.le μ x htT,hw,add_sub_cancel_left]

end Details

end Manuscript

#print axioms Manuscript.Details.weightedRoot_pred
#print axioms Manuscript.Details.shot_extended
#print axioms Manuscript.Details.regular_convolution

