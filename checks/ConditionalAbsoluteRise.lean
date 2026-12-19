import checks.ExitAndExposure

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

/-- Lower bound for the conditional absolute increment, in event form. -/
theorem abs_rise_lower (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hT : T ≤ 1)
    (hdr : 8*d ≤ r) (hr : 2*r^2 ≤ Cut.err a d * (t-s) * mass μ)
    (he : MeasurableSet[ℱ s] E) :
    (8/17)*r * (P.real E - P.real (E ∩ downside R d μ T)) ≤ ∫ w in E, |I t w - I s w| ∂P := by
  let B := downside R d μ T
  have ht' := ht.trans hT
  have hr' : 0 < r := by linarith only [hd,hdr]
  have hb : MeasurableSet B := downside_meas R ha hd μ (hs.trans (hst.trans ht))
  have G := wait_bounded hi hs hst ht' r
  have hz := (balance_endpoint ha hd hi hs hst ht').stopped_int G
  have hx := (rise_endpoint ha hd hi hs hst ht').stopped_int G
  have hu := price_bound ha hd hμ hi hs hst ht hT hdr hr
  have hp := integral_mono_ae (μ := P.restrict E)
    (hz.integrableOn.add (integrable_const (r^2)))
    ((hx.abs.integrableOn.const_mul ((17/8)*r)).add ((integrable_const (r^2)).indicator hb))
    (ae_restrict_of_ae hu)
  obtain ⟨h₀,h₁⟩ := stopped_estimates ha hd hi hs hst ht' hr' he
  simp only [Pi.add_apply] at hp
  rw [integral_add hz.integrableOn (integrable_const _),
    integral_add (hx.abs.integrableOn.const_mul _) ((integrable_const _).indicator hb),
    setIntegral_const,smul_eq_mul,integral_const_mul,setIntegral_indicator hb,
    setIntegral_const,smul_eq_mul,h₀,zero_add] at hp
  refine le_trans ?_ h₁
  apply (mul_le_mul_iff_right₀ hr').mp
  dsimp only [B] at hp
  linarith only [hp]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.abs_rise_lower

