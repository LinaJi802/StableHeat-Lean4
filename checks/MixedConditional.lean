import checks.ConditionalRemainder
import Mathlib.Probability.Martingale.Basic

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

def mixedTrack (T : ℝ) (f g : Surface) (X : SPDE.Path Ω) (r : ℝ) (w : Ω) :=
  mixed (f (T-r)) (g (T-r)) (X r w)

lemma tested_slope (hx : SPDE.Solution N μ X u) (hi : Geometric.Inputs a f g)
    (T : ℝ) (ht : 0 ≤ t) (A : Set Ω) :
    Tendsto (fun n => (testMean P A T f X t-testMean P A T (summed (mesh n) f g) X t)/mesh n)
      atTop (𝓝 (∫ w in A, mixedTrack T f g X t w ∂P)) :=
  transform_direction hx ht (data_of_inputs hi _).1 (data_of_inputs hi _).2 A

lemma vanish_ratio (ha : a ∈ Ioo (1:ℝ) 2) (C : ℝ) :
    Tendsto (fun n => mesh n ^ (a-1)*C) atTop (𝓝 0) := by
  have he := ((mesh_limit.mono_right nhdsWithin_le_nhds).rpow_const
    (Or.inr (sub_nonneg.mpr ha.1.le))).mul_const C
  rw [Real.zero_rpow (sub_pos.mpr ha.1).ne', zero_mul] at he
  exact he

theorem mixed_set (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hi : Geometric.Inputs a f g) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, mixedTrack T f g X t w ∂P) = ∫ w in A, mixedTrack T f g X s w ∂P := by
  obtain ⟨B,_,hb⟩ := hi.snd.base.bound
  have h₀ := zero_mean hx ha hi hs hst ht hA
  have hd := (tested_slope hx hi T (hs.trans hst) A).sub (tested_slope hx hi T hs A)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hd (squeeze_zero_norm (fun n => ?_)
    (vanish_ratio ha (a*B^a*variationCost P A u s t)))
  have hp := mesh_pos n
  have he := conditional_remainder hx ha hi hb hs hst ht hA hp.le
  rw [h₀,← sub_div,sub_sub_sub_cancel_left,Real.norm_eq_abs,abs_div,abs_of_pos hp,
    abs_sub_comm,div_le_iff₀ hp]
  refine he.trans_eq ?_
  rw [rpow_sub hp,rpow_one]
  field_simp

lemma mixed_conditional (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hi : Geometric.Inputs a f g) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    P[mixedTrack T f g X t | ℱ s] =ᵐ[P] mixedTrack T f g X s := by
  have hm := (mixed_meas (data_of_inputs hi (T-s)).1 (data_of_inputs hi (T-s)).2).comp
    (hx.adapted _ hs)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (show Integrable (mixedTrack T f g X t) P from mixed_integrable hx (hs.trans hst)
      (data_of_inputs hi _).1 (data_of_inputs hi _).2)
    (fun _ _ _ => (mixed_integrable hx hs (data_of_inputs hi (T-s)).1
      (data_of_inputs hi (T-s)).2).integrableOn)
    (fun _ hA _ => (mixed_set hx ha hi hs hst ht hA).symm) hm.aestronglyMeasurable).symm

end Details

end Manuscript

#print axioms Manuscript.Details.tested_slope
#print axioms Manuscript.Details.vanish_ratio
#print axioms Manuscript.Details.mixed_set
#print axioms Manuscript.Details.mixed_conditional

