import checks.SinkFatou

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
lemma K_time (hs : 0 < s) (x) : ContinuousAt (fun t => Heat.K t x) s := by
  unfold Heat.K
  have h₁ := (sqrt_pos_of_pos hs).ne'
  have h₂ : 2*s ≠ 0 := by positivity
  fun_prop (disch := first | assumption | positivity)

namespace Subheat
variable (U : Subheat s u)
include U

lemma at_start (x) : Tendsto (fun t => u t x) (𝓝[>] s) (𝓝 (u s x)) := by
  have h := U.heat.cont (x := (s,x)) ⟨self_mem_Ici,mem_univ _⟩
  have hm : MapsTo (fun t => (t,x)) (Ioi s) (Ici s ×ˢ univ) := fun _ ht =>
    ⟨Ioi_subset_Ici_self ht,mem_univ _⟩
  exact h.tendsto.comp ((continuous_id'.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin hm)

lemma pair_limit (hs : 0 < s) (x) :
    Tendsto (fun t => stepPair u s t x) (𝓝[>] s) (𝓝 (2*u s x/Heat.K s x)) := by
  have h : Tendsto (fun t => P (t-s) (u s) x) (𝓝[>] s) (𝓝 (u s x)) := by
    have h' := ((P_time (U.data le_rfl).toBB (U.spatial le_rfl) x).comp
      (show Continuous (fun t => t-s) by fun_prop)).continuousAt (x:=s)
    simpa only [Function.comp_def,sub_self,P_zero] using! (h'.continuousWithinAt (s:=Ioi s)).tendsto
  rw [two_mul]
  exact (h.add (U.at_start x)).div (K_time hs x).continuousWithinAt (K_pos hs _).ne'

lemma pair_nonneg (hs : 0 < s) (ht : s < t) (x) : 0 ≤ stepPair u s t x :=
  div_nonneg (add_nonneg (P_nonneg (U.nn s le_rfl) _ _) (U.nn _ ht.le _))
    (K_pos (hs.trans ht) _).le

lemma loss_nonneg (hs : 0 < s) (ht : s < t) (x) : 0 ≤ lossAt u s t x := by
  rw [lossAt_eq]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (U.free ht.le x)) (sub_pos.mpr ht).le)
    (U.pair_nonneg hs ht x)

end Subheat

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.K_time
#print axioms Manuscript.LinearEstimate.Subheat.at_start
#print axioms Manuscript.LinearEstimate.Subheat.pair_limit
#print axioms Manuscript.LinearEstimate.Subheat.pair_nonneg
#print axioms Manuscript.LinearEstimate.Subheat.loss_nonneg

