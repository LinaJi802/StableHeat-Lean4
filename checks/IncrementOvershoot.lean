import checks.IncrementHalt
import checks.BoundedOmittedJump

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]
open Growth.SourceStop

omit m [IsProbabilityMeasure P] in
lemma before_wait (I : ℝ → Ω → ℝ) (hs : 0 ≤ s) (hv : s ≤ v) (hvt : v ≤ t)
    (ht : t ≤ 1) (h : v < waitRise I s t r w) :
    |I v w - I s w| ≤ r := by
  by_contra! hh
  have hz : r < sizeRise I s t v w := by
    rwa [sizeRise,rise,min_eq_left hvt,min_eq_right hv]
  have hu := first_le ⟨hs.trans hv,hvt.trans ht⟩ hz
  rw [waitRise,← WithTop.coe_lt_coe,clipped_val] at h
  exact hu.not_gt (lt_of_lt_of_le h (min_le_left ..))

lemma stopped_rise_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (hr : 0 < r) :
    ∀ᵐ w ∂P, |rise I s t (waitRise I s t r w) w| ≤ r + d := by
  filter_upwards [hi.cadlag,bare_jump_bound ha hd hμ hi] with w hc hj
  let q := waitRise I s t r w
  have hq : s ≤ q := wait_after hst ht hr I w
  change |rise I s t q w| ≤ r + d
  rw [rise,min_eq_right hq]
  rcases lt_or_ge t q with h|h
  · rw [min_eq_right h.le]
    exact (before_wait I hs hst le_rfl ht h).trans (le_add_of_nonneg_right hd.le)
  rw [min_eq_left h]
  rcases hq.eq_or_lt with hx|hx
  · rw [hx,sub_self,abs_zero]; positivity
  let y := Function.leftLim (fun u => I (max u 0) w) q
  have hy : |y - I s w| ≤ r := by
    refine le_of_tendsto (((hc.tendsto_nhdsLT_leftLim q).sub_const (I s w)).abs) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds hx)] with v h₁ h₂
    have hl : v < q := h₁
    have hu : s ≤ v := h₂
    rw [max_eq_left (hs.trans hu)]
    exact before_wait I hs hu (hl.le.trans h) ht hl
  have hj' : |I q w - y| ≤ d := hj _ ⟨hs.trans_lt hx,h.trans ht⟩
  exact (abs_sub_le (I q w) y (I s w)).trans ((add_le_add hj' hy).trans_eq (add_comm _ _))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.before_wait
#print axioms Manuscript.Mesh.stopped_rise_bound

