import checks.IncrementHalt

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

lemma stop_abs_le [ℱ.IsComplete P] (h : Endpoint P ℱ I) (hτ : Bounded ℱ τ)
    (he : MeasurableSet[hτ.stop.measurableSpace] E) :
    (∫ w in E, |I (τ w) w| ∂P) ≤ ∫ w in E, |I 1 w| ∂P := by
  refine le_trans ?_ (setIntegral_abs_condExp_le (μ := P) he (I 1))
  exact le_of_eq (integral_congr_ae (ae_restrict_of_ae
    ((h.optional hτ).mono fun _ hw => congrArg (fun x => |x|) hw)))

lemma stopped_estimates (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hr : 0 < r) (he : MeasurableSet[ℱ s] E) :
    let τ := waitRise I s t r
    (∫ w in E, balance R d μ I s t (τ w) w ∂P) = 0 ∧
    (∫ w in E, |rise I s t (τ w) w| ∂P) ≤ ∫ w in E, |I t w - I s w| ∂P := by
  let _ := R.toNoise.complete
  let G := wait_bounded hi hs hst ht r
  have hE := G.stop.le_measurableSpace_of_const_le (i := s)
    (fun w => WithTop.coe_le_coe.mpr (wait_after hst ht hr I w)) E he
  refine ⟨((balance_endpoint ha hd hi hs hst ht).mean_event G hE).trans
    (balance_at_one ha hd hi hs hst ht he),?_⟩
  refine (stop_abs_le (rise_endpoint ha hd hi hs hst ht) G hE).trans_eq ?_
  simp only [rise,min_eq_right ht,min_eq_right (hst.trans ht)]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.stop_abs_le
#print axioms Manuscript.Mesh.stopped_estimates

