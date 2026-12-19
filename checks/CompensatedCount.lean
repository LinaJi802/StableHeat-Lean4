import checks.EffectiveCounter

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Levy Cut Cloud
variable {a d v u x y z r t b s T R C : ℝ} {μ η : SPDE.State} {n k : ℕ}
  {ω : World} {p : Mark}

def gatedTotal (a d : ℝ) (μ : SPDE.State) (n : ℕ) (t : ℝ) :=
  ∫⁻ y, ∫⁻ ω, gateLimit a d μ n ω t y ∂base a

lemma gated_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n)
    (ht : 0 < t) : gatedTotal a d μ n t ≤ ENNReal.ofReal (mass μ) := by
  rw [← heat_total μ ht]
  apply lintegral_mono
  intro y
  refine le_trans (lintegral_mono fun ω => ?_) (control ha hd μ t ht y)
  unfold gateLimit
  split
  · exact le_rfl
  · exact zero_le

lemma gated_identity (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T n) :
    (∫⁻ ω, gatedCount a d T μ n ω ∂base a) =
      ENNReal.ofReal (Cut.count a d) * ∫⁻ s in Ioc 0 T, gatedTotal a d μ n s := by
  have he := insertion_mean (gateLimit_Borel a d μ n) (gateLimit_before a d μ n)
    (f := hitMark a d T) (hitMark_meas a d T)
  have h₀ : (∫⁻ s in Ioi (0:ℝ),
      (Ioc 0 T).indicator (fun s => ENNReal.ofReal (Cut.count a d) * gatedTotal a d μ n s) s) =
        ENNReal.ofReal (Cut.count a d) * ∫⁻ s in Ioc 0 T, gatedTotal a d μ n s := by
    rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine he.trans (Eq.trans ?_ h₀)
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioc 0 T
  · rw [indicator_of_mem hs,gatedTotal,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [Cut.good ha hd μ] with ω hw
    have hf : gateLimit a d μ n ω s y ≠ ∞ := by
      unfold gateLimit
      split
      · exact hw.finite_limit (zero_lt_one.trans ha.1) hd.le s y
      · exact ENNReal.zero_ne_top
    rw [← Cut.jump_count ha hd hf,
      ← lintegral_indicator_one (measurableSet_lt (measurable_const (a := (0:ℝ≥0∞)))
        (mjump a d measurable_id' measurable_const))]
    exact lintegral_congr fun z => by simp [hitMark,hs,indicator_apply]
  · simp only [hitMark,hs,false_and,ite_false,lintegral_zero,indicator_of_notMem hs]

end Details

end Manuscript

#print axioms Manuscript.Details.gated_bound
#print axioms Manuscript.Details.gated_identity

