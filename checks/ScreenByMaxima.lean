import checks.ScreenByProjection
import checks.ScreeningEvents
import checks.PointDistribution
import checks.Contract

noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

theorem screening_by_projection (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∃ c > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ C₀ > 0,
    ∀ᵐ z ∂spacetime, z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1/4 → ∀ J : ℕ,
      let ε := (1/2:ℝ)^J
      c * ε^ρ a (eigenvalue a) ≤ P.real
        {w | ε^(-γ a)*densityOn u w z ∈ Icc c₁ c₂ ∧
          (∫ _ : ℝ, (1:ℝ) ∂(X z.1.toNNReal w : Measure ℝ)) ≤ c₃ ∧
          ∀ k ∈ Icc 1 J, screenSum a L z.2 (X z.1.toNNReal w) k ≤ η*k+C₀} := by
  have hu := ((weakEquation_iff ha).mp S).extend.solution ha
  rw [eigenvalue_eq ha]
  filter_upwards [Mix.screen_by_projection ha hμ hu hη] with L hL
  obtain ⟨c,hc,B,hs⟩ := hL
  refine ⟨c,hc,B.c₁,B.p₁,B.c₂,B.p₂,B.c₃,B.p₃,B.C₀,B.p₀,?_⟩
  filter_upwards [hs] with z hz ht hx J
  refine (hz ht (hx.trans (by norm_num)) J).trans (measureReal_mono ?_)
  intro w hw
  refine ⟨hw.1,(eval_one (X z.1.toNNReal w)).trans_le hw.2.1,fun k hk => ?_⟩
  rw [← ledger_eq]
  exact hw.2.2 k hk.2

end StableHeat.Statement

#print axioms StableHeat.Statement.screening_by_projection
end

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

open Scales

theorem proposition34_by_maxima : Proposition34.{u} := by
  intro a ha μ hμ η hη
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,hx⟩ := Mesh.existence_by_compactness a ha μ
  filter_upwards [Statement.screening_by_projection ((solution_iff (bundle hn) ha).mp hx) ha hμ hη] with L hL
  obtain ⟨c,hc,c₁,h₁,c₂,h₂,c₃,h₃,C₀,h₀,h⟩ := hL
  refine ⟨c,hc,c₁,h₁,c₂,h₂,c₃,h₃,C₀,h₀,?_⟩
  intro Ω' m' Q hQ 𝓖 M Y t hm hy
  filter_upwards [point_distribution ha hn hx hm hy,h] with z hd hz hbox J
  have he := hd.measure_mem_eq (measurable_event a L z.2 η c₁ c₂ c₃ C₀ J)
  exact (hz hbox.1 hbox.2 J).trans_eq (congrArg ENNReal.toReal he)

end Manuscript

#print axioms Manuscript.proposition34_by_maxima


