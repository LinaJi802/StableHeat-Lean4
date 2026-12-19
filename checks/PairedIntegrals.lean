import checks.CorrectedStatement
import checks.ActualExcess
import checks.CutLawProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open StableHeat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {a d s t T : ℝ} {μ : State} {X : Path Ω} {v : Density Ω} {N : Ω → Measure Mark}
  {R : HalfLine.Rain a P 𝓕} {φ : ℝ → ℝ} {I J : Process Ω}

theorem identity : IsometryFactor := by
  intro a ha d hd w hw
  exact Mesh.exact_noise_error ha hd hw

lemma cut_eq (R : HalfLine.Rain a P 𝓕) (μ d φ t) :
    cut a d ((build a).field R.N μ d) φ t =
      Poisson.segmentField (Mesh.cutoff a d φ (R.extend.field d μ)) 0 t := by
  funext w p
  unfold cut Poisson.segmentField Cutoff.Construction.field
  split
  next hp =>
    rw [Real.coe_toNNReal _ hp.1.le]
    rfl
  rfl

lemma full_eq (R : HalfLine.Rain a P 𝓕) (μ d φ t) :
    full a ((build a).field R.N μ d) φ t =
      Poisson.segmentField (Mesh.tested a φ (R.extend.field d μ)) 0 t := by
  funext w p
  unfold full Poisson.segmentField Cutoff.Construction.field
  split
  next hp =>
    rw [Real.coe_toNNReal _ hp.1.le]
    rfl
  rfl

variable [IsProbabilityMeasure P]

theorem pair_iff (R : HalfLine.Rain a P 𝓕) :
    Pair a d T P 𝓕 R.N ((build a).field R.N μ d) φ I J ↔
    Poisson.IntegralOn R.extend.toNoise (Mesh.cutoff a d φ (R.extend.field d μ)) T I ∧
    Poisson.IntegralOn R.extend.toNoise (Mesh.tested a φ (R.extend.field d μ)) T J := by
  have hh (t) (ht : t ∈ Icc 0 T) :
      (Integral a P 𝓕 R.N t.toNNReal (cut a d ((build a).field R.N μ d) φ t) (I t) ∧
       Integral a P 𝓕 R.N t.toNNReal (full a ((build a).field R.N μ d) φ t) (J t)) ↔
      (Poisson.ProbIntegral R.extend.toNoise 0 t
        (Poisson.segmentField (Mesh.cutoff a d φ (R.extend.field d μ)) 0 t) (I t) ∧
       Poisson.ProbIntegral R.extend.toNoise 0 t
        (Poisson.segmentField (Mesh.tested a φ (R.extend.field d μ)) 0 t) (J t)) := by
    rw [integral_iff R,integral_iff R,HalfLine.compensated_iff,HalfLine.compensated_iff,
      Real.coe_toNNReal _ ht.1,cut_eq,full_eq]
  constructor
  · rintro ⟨hc,hj,he⟩
    exact ⟨⟨hc,fun t ht => ((hh t ht).mp (he t ht)).1⟩,⟨hj,fun t ht => ((hh t ht).mp (he t ht)).2⟩⟩
  rintro ⟨hi,hj⟩
  exact ⟨hi.cadlag,hj.cadlag,fun t ht => (hh t ht).mpr ⟨hi.fixed t ht,hj.fixed t ht⟩⟩

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.identity
#print axioms Manuscript.Replacement.cut_eq
#print axioms Manuscript.Replacement.full_eq
#print axioms Manuscript.Replacement.pair_iff

