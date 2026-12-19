import checks.BareIncrement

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

lemma against_past (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (he : MeasurableSet[ℱ s] E) (hy : MemLp Y 2 P) (hm : Measurable[ℱ s] Y) :
    (∫ w in E, Y w * (I t w - I s w) ∂P) = 0 := by
  have ht' := (bare_variance ha hd hi ⟨hs.trans hst,ht⟩).1
  have hs' := (bare_variance ha hd hi ⟨hs,hst.trans ht⟩).1
  have hproj := bare_condition ha hd hi hs hst ht
  have hmul := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
    (hy.integrable_mul ht') (ht'.integrable (by norm_num))
  simp only [mul_sub]
  change (∫ w in E, (Y * I t) w - (Y * I s) w ∂P) = 0
  rw [integral_sub (hy.integrable_mul ht').integrableOn (hy.integrable_mul hs').integrableOn,
    sub_eq_zero]
  rw [← setIntegral_condExp (ℱ.le s) (hy.integrable_mul ht') he]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hmul,hproj] with w hw hv
  rw [hw,Pi.mul_apply,Pi.mul_apply,hv]

lemma bare_project (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (he : MeasurableSet[ℱ s] E) :
    (∫ w in E, I t w ∂P) = ∫ w in E, I s w ∂P := by
  have hproj := bare_condition ha hd hi hs hst ht
  rw [integral_congr_ae (ae_restrict_of_ae hproj),setIntegral_condExp (ℱ.le _)
    (bare_fixed ha hd hi ⟨hs.trans hst,ht⟩).centered.1 he]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.against_past
#print axioms Manuscript.Mesh.bare_project

