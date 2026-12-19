import checks.IntegratedComparison

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C H L b k ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
open Geometric Jump.Tune
variable {d : ℝ → ℝ}

theorem critical_limit (θ : Measure ℝ) [IsFiniteMeasure θ] (T)
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L) :
    Tendsto (fun H => (∫ h in Ioc 0 H, window θ T P τ a hL u v H h)/H) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := short_time θ T hx hy ha hτ hL
  obtain ⟨E⟩ := Lambda_ground ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun b : ℝ => B*b^drain a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x := B)).mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (drain_pos ha))
  have hp : 0 < ε/3 := by positivity
  obtain ⟨b,he,hm⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (ht.eventually (gt_mem_nhds hp))).exists
  obtain ⟨d,_,_,_,C,_,hc,hd⟩ := comparable_integrated θ T hx hy ha hτ hl hL he hp E
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    hd.eventually (gt_mem_nhds hp)] with H hH h'
  have hw := hb H hH.1 1 ⟨zero_lt_one,le_rfl⟩
  rw [one_mul] at hw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (integral_nonneg_of_ae hw.nn) hH.1.le)]
  have hu := mul_pos he.1 hH.1
  have hU := mul_le_of_le_one_left hH.1.le he.2
  have hi : IntegrableOn (window θ T P τ a hL u v H) (Ioc 0 H) := hw.int
  have hz : (∫ r in Ioc 0 (b*H), window θ T P τ a hL u v H r)/H ≤ B*b^drain a := by
    rw [div_le_iff₀ hH.1]
    exact (hb H hH.1 b he).le.trans (mul_le_mul_of_nonneg_left (Lambda_le hl hH.1 hH.2)
      (mul_nonneg hB.le (rpow_nonneg he.1.le _)))
  rw [← Ioc_union_Ioc_eq_Ioc hu.le hU,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right hU))
    (hi.mono_set (Ioc_subset_Ioc_left hu.le)),add_div]
  exact (add_le_add hz (hc H hH)).trans_lt (by linarith only [hm,h'])

end Details

end Manuscript

#print axioms Manuscript.Details.critical_limit

