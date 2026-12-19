import checks.VarianceProjection
import StableHeat.Tight.Mass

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

lemma balance_int (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hv : 0 ≤ v) :
    Integrable (balance R d μ I s t v) P :=
  (rise_lp ha hd hi hs hst ht hv).integrable_sq.sub
    ((wealth_int R ha hd μ (le_min hv (hs.trans hst))).const_mul _)

lemma balance_right (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I) (s t) :
    ∀ᵐ w ∂P, IsRightContinuous (fun v => balance R d μ I s t (max v 0) w) := by
  filter_upwards [rise_right (s := s) (t := t) hi,(R.regular ha hd μ).cadlag] with w hw hx v
  have hm : IsRightContinuous (fun v => wealth R d μ (max v 0) w) :=
    (hx.continuous_comp mass_cont).isRightContinuous
  have hc : Continuous (fun v : ℝ => Cut.err a d * (min (max v 0) t - min (max v 0) s)) :=
    continuous_const.mul (((continuous_id.max continuous_const).min continuous_const).sub
      ((continuous_id.max continuous_const).min continuous_const))
  exact ((hw v).pow 2).sub ((hc.continuousWithinAt).mul
    (stopped_right_limit (f := fun r => wealth R d μ r w) (t := t) hm v))

lemma balance_endpoint (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Endpoint P ℱ (balance R d μ I s t) := by
  have hi' := balance_int ha hd hi hs hst ht zero_le_one
  refine ⟨hi',?_,balance_right ha hd hi s t⟩
  intro v hv
  have hr : Measurable[ℱ v] (wealth R d μ (min v t)) :=
    Cut.mass_meas.comp (((R.regular ha hd μ).adapted _ (le_min hv.1 (hs.trans hst))).mono
      (ℱ.mono (min_le_left ..)) le_rfl)
  have hm : Measurable[ℱ v] (balance R d μ I s t v) :=
    ((rise_measurable hi hs hst ht hv.1).pow_const 2).sub (measurable_const.mul hr)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le v) hi'
    (fun _ _ _ => (balance_int ha hd hi hs hst ht hv.1).integrableOn)
    (fun _ he _ => balance_project ha hd hi hs hst ht hv.1 he)
    hm.aestronglyMeasurable).symm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.balance_int
#print axioms Manuscript.Mesh.balance_right
#print axioms Manuscript.Mesh.balance_endpoint

