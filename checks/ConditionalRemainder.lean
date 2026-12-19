import checks.LaplaceDirection
import StableHeat.Past.Mild

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}

def testMean (P : Measure Ω) (A : Set Ω) (T : ℝ) (f : Surface) (X : SPDE.Path Ω) (r : ℝ) :=
  ∫ w in A, transform (f (T-r)) (X r w) ∂P

def variationCost (P : Measure Ω) (A : Set Ω) (u : SPDE.Density Ω) (s t : ℝ) :=
  ∫ q, SPDE.total (u q.2 q.1) ∂clock (P.restrict A) s t

lemma mean_single (P : Measure Ω) (A : Set Ω) (T : ℝ) (f : Surface) (X : SPDE.Path Ω) (r : ℝ) :
    Dynkin.meanObs (P.restrict A) X X (SPDE.reverse T f) (SPDE.reverse T Ito.zero) r r =
      testMean P A T f X r := by
  simp only [Dynkin.meanObs,Dynkin.obs,SPDE.reverse,testMean,transform,Ito.zero,SPDE.eval,
    integral_zero,add_zero]

theorem conditional_remainder (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hi : Geometric.Inputs a f g) (hb : ∀ r z, |g r z| ≤ B)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hA : MeasurableSet[ℱ s] A) (hd : 0 ≤ δ) :
    |testMean P A T (summed δ f g) X t - testMean P A T (summed δ f g) X s| ≤
      a*δ^a*B^a * variationCost P A u s t := by
  have hm := Dynkin.mild_on hA (hx.segment t) (hx.segment t) ha (inputs_sum hi hd)
    Ito.zero_flow hs hst ht
  have hv := hm.value
  rw [mean_single,mean_single] at hv
  have hc : clock (P.restrict A) s t ≤ clock P s t :=
    Dynkin.clock_le Measure.restrict_le_self
  have hk := ((hx.total_integrable hs t).mono_measure hc).const_mul (a*δ^a*B^a)
  rw [← hv,variationCost,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hm.int.abs hk ?_)
  filter_upwards [ae_mono hc (hx.slices hs t)] with q hq
  simp only [Dynkin.source,SPDE.reverse]
  rw [show Ito.zero (T-q.2) = fun _ => 0 from rfl]
  have hd' := sum_test_data hi hd (T-q.2)
  rw [force_one (zero_lt_one.trans ha.1) hd' hq, hq.total]
  exact gen_remainder ha hi hd hb _ _

lemma zero_mean (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hi : Geometric.Inputs a f g) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hA : MeasurableSet[ℱ s] A) : testMean P A T f X t = testMean P A T f X s := by
  obtain ⟨_,_,hb⟩ := hi.snd.base.bound
  have h := conditional_remainder hx ha hi hb hs hst ht hA (le_refl (0:ℝ))
  have he : summed 0 f g = f := by ext; simp [summed]
  rw [he,Real.zero_rpow (zero_lt_one.trans ha.1).ne',mul_zero,zero_mul,zero_mul,
    abs_nonpos_iff,sub_eq_zero] at h
  exact h

end Details

end Manuscript

#print axioms Manuscript.Details.conditional_remainder
#print axioms Manuscript.Details.zero_mean

