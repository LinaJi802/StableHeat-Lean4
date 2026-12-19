import checks.RecordedExit
import checks.MassDownside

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

lemma price_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hT : T ≤ 1)
    (hdr : 8*d ≤ r) (hr : 2*r^2 ≤ Cut.err a d * (t-s) * mass μ) :
    let τ := waitRise I s t r
    ∀ᵐ w ∂P, balance R d μ I s t (τ w) w + r^2 ≤
      (17/8)*r*|rise I s t (τ w) w| + (downside R d μ T).indicator (fun _ => r^2) w := by
  let τ := waitRise I s t r
  have hr' : 0 < r := by linarith only [hd,hdr]
  have ht' := ht.trans hT
  have hk := (Cut.err_pos ha hd).le
  filter_upwards [stopped_rise_bound ha hd hμ hi hs hst ht' hr',outside_downside R ha hd μ T,
    stopped_or_final hi s t r] with w hx hw hg
  have hq : 0 ≤ Cut.err a d * (min (τ w) t - min (τ w) s) * wealth R d μ (min (τ w) t) w :=
    mul_nonneg (mul_nonneg hk (sub_nonneg.mpr (min_le_min_left _ hst))) (mass_nn _)
  unfold balance
  by_cases h : w ∈ downside R d μ T
  · rw [indicator_of_mem h]
    exact add_le_add_left (price_simple hr' hx hdr hq) _
  rw [indicator_of_notMem h,add_zero]
  apply price_sharpen hr' hx hdr hq
  rcases hg with hg|hg
  · left
    have hτ : τ w = 1 := hg
    rw [hτ,min_eq_right ht',min_eq_right (hst.trans ht')]
    refine le_trans (show r^2 ≤ (Cut.err a d * (t-s) * mass μ) / 2 by linarith only [hr]) ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hw h t ⟨hs.trans hst,ht⟩)
      (mul_nonneg hk (sub_nonneg.mpr hst))
  exact Or.inr hg

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.price_bound

