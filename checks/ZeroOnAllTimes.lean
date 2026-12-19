import checks.ZeroAtFixedTimes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {a : ℝ} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω}
variable (ha : a ∈ Ioo (1:ℝ) 2) (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N 0 X v)
include ha hn hx

theorem zero_on_rationals :
    ∀ᵐ w ∂P, ∀ q : ℚ, X (q:ℝ).toNNReal w = 0 :=
  ae_all_iff.mpr fun _ => zero_by_transform ha hn hx _

theorem zero_from_conditional : ∀ᵐ w ∂P, ∀ t : ℝ≥0, X t w = 0 := by
  have H := (dynamics_iff hn ha).mp hx
  filter_upwards [zero_on_rationals ha hn hx,H.cadlag] with w hw hc t
  let Y : ℝ → State := fun s => X (max s 0).toNNReal w
  have ht : Tendsto Y (𝓝[>] (t:ℝ)) (𝓝 (X t w)) := by
    simpa only [max_eq_left t.coe_nonneg,Real.toNNReal_coe] using
      (hc.isRightContinuous (t:ℝ)).tendsto
  apply tendsto_nhds_unique_of_frequently_eq ht
    (tendsto_const_nhds (x := (0:State)))
  intro hbad
  obtain ⟨b,hb,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hbad
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t:ℝ) < b from hb)
  refine hu (show (q:ℝ) ∈ Ioc (t:ℝ) b from ⟨hq,hq'.le⟩) ?_
  simpa only [Y,max_eq_left (t.coe_nonneg.trans hq.le)] using hw q

theorem zero_from_conditional_mean : ∀ᵐ w ∂P, ∀ t : ℝ≥0, X t w = 0 := by
  have H := (dynamics_iff hn ha).mp hx
  have h := SPDE.of_fixed_times (P := P) (X := fun r => X r.toNNReal)
    (Y := fun _ _ => 0) H.cadlag (ae_of_all _ fun _ => IsCadlag.const)
    (fun t _ => zero_by_mean ha hn hx t.toNNReal)
  filter_upwards [h] with w hw t
  simpa only [Real.toNNReal_coe] using hw t t.coe_nonneg

end Manuscript

#print axioms Manuscript.zero_on_rationals
#print axioms Manuscript.zero_from_conditional
#print axioms Manuscript.zero_from_conditional_mean

