import checks.AllCutoffReadings
import checks.PairedIntegrals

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
variable [IsProbabilityMeasure P]

/-- The identities on the nonnegative half-line suffice to use the
localized equation with real time. -/
theorem real_equation (R : HalfLine.Rain a P 𝓕) (h : Cutoff.Equation a d P 𝓕 R.N μ X v) :
    Paper.Process P (HalfLine.extendTime 𝓕) μ (fun t => X t.toNNReal) (fun t => v t.toNNReal) ∧
    Truncated.Weak R.extend.toNoise d (fun t => X t.toNNReal) (fun t => v t.toNNReal) := by
  obtain ⟨had,hc,hi,hn,hp,hr,he⟩ := h
  have hi' : ∀ᵐ w ∂P, X (0:ℝ).toNNReal w = μ := by simpa using hi
  refine ⟨⟨fun t _ => had t.toNNReal,hc.mono (fun _ hw => HalfLine.cadlag_iff.mp hw),hi',
    fun _ => hn _,HalfLine.predictable_iff.mp hp,hr⟩,?_⟩
  intro f hf t ht
  obtain ⟨I,_,hI,hE⟩ := he f hf.1 hf.2
  have hJ := HalfLine.compensated_iff.mp ((integral_iff R).mp (hI t.toNNReal))
  rw [Real.coe_toNNReal _ ht] at hJ
  apply hJ.toLocal.congr
  filter_upwards [hE,hi'] with w hw hw'
  have hy := hw t.toNNReal
  rw [Real.coe_toNNReal _ ht] at hy
  unfold Joint.output SPDE.drift SPDE.lap SPDE.eval
  simp only [hy,hw']
  ring

theorem any_pair_iff (R : HalfLine.Rain a P 𝓕) :
    Pair a d T P 𝓕 R.N v φ I J ↔
    Poisson.IntegralOn R.extend.toNoise (Mesh.cutoff a d φ (fun t => v t.toNNReal)) T I ∧
    Poisson.IntegralOn R.extend.toNoise (Mesh.tested a φ (fun t => v t.toNNReal)) T J := by
  have hh (t) (ht : t ∈ Icc 0 T) :
      (Integral a P 𝓕 R.N t.toNNReal (cut a d v φ t) (I t) ∧
       Integral a P 𝓕 R.N t.toNNReal (full a v φ t) (J t)) ↔
      (Poisson.ProbIntegral R.extend.toNoise 0 t
        (Poisson.segmentField (Mesh.cutoff a d φ (fun r => v r.toNNReal)) 0 t) (I t) ∧
       Poisson.ProbIntegral R.extend.toNoise 0 t
        (Poisson.segmentField (Mesh.tested a φ (fun r => v r.toNNReal)) 0 t) (J t)) := by
    rw [integral_iff R,integral_iff R,HalfLine.compensated_iff,HalfLine.compensated_iff,
      Real.coe_toNNReal _ ht.1]
    rfl
  constructor
  · rintro ⟨hc,hj,he⟩
    exact ⟨⟨hc,fun t ht => ((hh t ht).mp (he t ht)).1⟩,⟨hj,fun t ht => ((hh t ht).mp (he t ht)).2⟩⟩
  rintro ⟨hi,hj⟩
  exact ⟨hi.cadlag,hj.cadlag,fun t ht => (hh t ht).mpr ⟨hi.fixed t ht,hj.fixed t ht⟩⟩

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.real_equation
#print axioms Manuscript.Replacement.any_pair_iff

