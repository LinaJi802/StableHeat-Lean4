import checks.ArbitraryCutoffProcess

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

/-- The same bound for every solution of the cutoff equation, including
all choices of the two integral versions. -/
theorem upper_of_equation (R : HalfLine.Rain a P 𝓕)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (h : Cutoff.Equation a d P 𝓕 R.N μ X v) :
    Upper a d P 𝓕 R.N μ X v := by
  intro T hT φ hs hk
  have hf : SPDE.Test φ := ⟨hs,hk⟩
  obtain ⟨hp,hw⟩ := real_equation R h
  obtain ⟨F,hu,hb⟩ := hw.reading hp ha hd hT
  constructor
  · obtain ⟨I,hc,hi,he⟩ := h.2.2.2.2.2.2 φ hs hk
    obtain ⟨J,hj⟩ := (Mesh.two_processes R.extend.toNoise ha hT hf.meas
      (HalfLine.supNorm_bound hf) hu hb).1
    refine ⟨fun t => I t.toNNReal,J,(any_pair_iff R).mpr ⟨⟨?_,?_⟩,hj⟩,?_⟩
    · exact hc.mono (fun _ hI => HalfLine.cadlag_iff.mp hI)
    · intro t ht
      have hI := HalfLine.compensated_iff.mp ((integral_iff R).mp (hi t.toNNReal))
      rw [Real.coe_toNNReal _ ht.1] at hI
      exact hI
    · filter_upwards [he] with w hw' t ht
      have hy := hw' t.toNNReal
      rwa [Real.coe_toNNReal _ ht] at hy
  intro I J hP
  obtain ⟨hi,hj⟩ := (any_pair_iff R).mp hP
  have hh := Mesh.first_replacement ha hd hT hf.meas (HalfLine.supNorm_bound hf) hu hb hi hj
  refine ⟨hh.int,hh.le.trans_eq ?_⟩
  change 4 * C a * size φ ^ 2 * (T * (μ.mass : ℝ)) * d ^ (2-a) =
    4 * (C a * size φ ^ 2 * T * (μ.mass : ℝ) * d ^ (2-a))
  ring

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.upper_of_equation

