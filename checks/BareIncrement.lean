import checks.MaskedSegment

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

lemma bare_increment (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∃ X, Poisson.IsIntegral R.toNoise False s t (segmentField (bare R d μ) s t) X ∧
      ∀ᵐ w ∂P, I t w - I s w = X w := by
  have hc := cost_of_square ((bare_known R d μ).segment 0 t)
    (bare_square R ha hd μ (hs.trans hst))
  obtain ⟨X,hx⟩ := hc.increment R.toNoise hs hst
  rw [segment_iterate _ hs le_rfl] at hx
  have ht' := bare_fixed ha hd hi ⟨hs.trans hst,ht⟩
  have hs' := bare_fixed ha hd hi ⟨hs,hst.trans ht⟩
  have he := ht'.unique (hs'.join hx le_rfl hs hst)
    (ae_of_all _ fun q => (segment_join _ hs hst _ _).symm)
  exact ⟨X,hx,he.mono fun w hw => by rw [hw]; simp⟩

lemma bare_null (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, I 0 w = 0 := by
  have hz := bare_fixed ha hd hi ⟨le_rfl,hT⟩
  exact hz.unique (Poisson.zero R.toNoise False 0 0)
    (ae_of_all _ fun q => by simp [segmentField])

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.bare_increment
#print axioms Manuscript.Mesh.bare_null

