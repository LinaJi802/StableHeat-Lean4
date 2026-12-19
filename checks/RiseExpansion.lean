import checks.ConditionalVariance
import checks.OrthogonalRise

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

lemma bare_lp (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I) (hs : 0 ≤ s) (ht : s ≤ 1) :
    MemLp (I s) 2 P := (bare_variance ha hd hi ⟨hs,ht.trans (by norm_num)⟩).1

lemma expansion (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hv : s ≤ v) (hvt : v ≤ t) (ht : t ≤ 1)
    (he : MeasurableSet[ℱ v] E) :
    (∫ w in E, (I t w - I s w)^2 ∂P) = (∫ w in E, (I v w - I s w)^2 ∂P)
      + Cut.err a d * (t-v) * ∫ w in E, wealth R d μ v w ∂P := by
  have hs' := bare_lp ha hd hi hs (hv.trans (hvt.trans ht))
  have hv' := bare_lp ha hd hi (hs.trans hv) (hvt.trans ht)
  have ht' := bare_lp ha hd hi (hs.trans (hv.trans hvt)) ht
  have h₃ : t ≤ 3 := ht.trans (by norm_num)
  have hx : MemLp (fun w => I v w - I s w) 2 P := hv'.sub hs'
  have hy : MemLp (fun w => I t w - I v w) 2 P := ht'.sub hv'
  have hxy : Integrable (fun w => (I v w - I s w) * (I t w - I v w)) P :=
    hx.integrable_mul hy
  have hm : Measurable[ℱ v] (fun w => I v w - I s w) :=
    (hi.adapted _ ⟨hs.trans hv,hvt.trans h₃⟩).sub
      ((hi.adapted _ ⟨hs,hv.trans (hvt.trans h₃)⟩).mono (ℱ.mono hv) le_rfl)
  have h₀ := against_past ha hd hi (hs.trans hv) hvt h₃ he hx hm
  have hm' : Integrable (fun w => (I v w - I s w)^2 + 2*((I v w - I s w)*(I t w - I v w))) P :=
    hx.integrable_sq.add (hxy.const_mul _)
  have e (w) : (I t w - I s w)^2 =
      (I v w - I s w)^2 + 2*((I v w - I s w)*(I t w - I v w)) + (I t w - I v w)^2 := by ring
  simp_rw [e]
  rw [integral_add hm'.integrableOn hy.integrable_sq.integrableOn,
    integral_add hx.integrable_sq.integrableOn (hxy.const_mul _).integrableOn,integral_const_mul,h₀,
    bare_second ha hd hi (hs.trans hv) hvt h₃ he,mul_zero,add_zero]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.bare_lp
#print axioms Manuscript.Mesh.expansion

