import checks.ChargeRight

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}


theorem charge_times (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ w ∂base a, ∀ r ∈ Icc s t, mass (state a d μ r w) - mass (state a d μ s w) =
      centered a (charge a d μ s r) w := by
  have h := charge_aware ha hd μ hs (hst.trans (le_add_of_nonneg_right zero_le_one))
  have hi : ∀ᵐ w ∂base a, Integrable (charge a d μ s (t+1) w) (intensity a) :=
    h.int.prod_right_ae
  filter_upwards [charge_rational ha hd μ hs,good ha hd μ,h.compensation.1,hi]
    with w hw hg hn hp r hr
  have hc := (hg.cadlag (zero_lt_one.trans ha.1) hd.le).continuous_comp mass_cont
  have ht := hr.2.trans_lt (lt_add_one t)
  have hl := (charge_right hn ht).sub (charge_right hp ht)
  obtain ⟨q,hq,_,he⟩ := Paper.short_sequence r
  have hm : Tendsto q atTop (𝓝[>] r) := he.mono_right (nhdsWithin_mono _ inter_subset_right)
  have hk := ((hc.isRightContinuous r).tendsto.comp hm).sub_const (mass (state a d μ s w))
  simp only [comp_apply,max_eq_left (hs.trans hr.1)] at hk
  refine tendsto_nhds_unique (hk.congr' ?_) (hl.comp hm)
  filter_upwards [he.eventually self_mem_nhdsWithin] with n hq'
  simpa only [comp_apply,max_eq_left ((hs.trans hr.1).trans (hq n)),centered,sumN,price]
    using! hw (q n) hq'.1 (hr.1.trans (hq n))

lemma charge_cap (τ : World → WithTop ℝ) (a d μ s t w) :
    through τ (charge a d μ s t) w = charge a d μ s ((capAt τ t w).untopD 0) w := by
  funext p
  have he : p.1 ≤ (capAt τ t w).untopD 0 ↔ ↑p.1 ≤ τ w ∧ p.1 ≤ t := by
    rw [← WithTop.coe_le_coe (α := ℝ), ← (coe_time_le (capAt_le τ t w)).1,
      capAt,le_min_iff,WithTop.coe_le_coe]
  by_cases h : ↑p.1 ≤ τ w <;> simp [through,charge,reward,he,h]

end Details

end Manuscript

#print axioms Manuscript.Details.charge_times
#print axioms Manuscript.Details.charge_cap

