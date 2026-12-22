import RevisedConsistency
import Stable1222Limit
import Stable1222Step
import Analytic1222
import AnalyticTable1222

/-!
# stable_1222.tex

The manuscript uses the variational ODE definition at the quadratic endpoint.
All assertions on 1 < a < 2 use the original mild-equation definition.
The new probabilistic assertions use the Schwartz test formulation.
-/
noncomputable section
namespace Manuscript.Stable1222
open Set Filter Topology MeasureTheory ProbabilityTheory Revision
open scoped NNReal ENNReal
open StableHeat.Endpoint1222 (Λ₂)

private theorem spectrum_eq {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) :
    Λ a = StableHeat.Lambda a := StableHeat.Statement.eigenvalue_eq ha

/-- Equality of the left limit with the independent endpoint variational value. -/
theorem gaussian_limit : Tendsto Λ (𝓝[<] (2:ℝ)) (𝓝 Λ₂) := by
  apply StableHeat.Endpoint1222.interior_limit.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ) < 2 by norm_num)] with a ha
  exact (spectrum_eq ha).symm

theorem proposition214 :
    Tendsto Λ (𝓝[<] (2:ℝ)) (𝓝 Λ₂) ∧
    1 < Λ (19/10) ∧ Λ₂ < 1 ∧ ∃! c : ℝ, c ∈ Ioo (19/10:ℝ) 2 ∧ Λ c = 1 := by
  obtain ⟨hl,hr⟩ := StableHeat.Endpoint1222.analytic_signs
  refine ⟨gaussian_limit,?_,hr,?_⟩
  · rw [spectrum_eq (a := 19/10) ⟨by norm_num,by norm_num⟩]
    exact hl
  obtain ⟨c,⟨hc,he⟩,hu⟩ := StableHeat.Endpoint1222.analytic_root
  refine ⟨c,⟨hc,(spectrum_eq ⟨by linarith [hc.1],hc.2⟩).trans he⟩,?_⟩
  rintro a ⟨ha,h⟩
  exact hu a ⟨ha,(spectrum_eq ⟨by linarith [ha.1],ha.2⟩).symm.trans h⟩

theorem remark215 :
    Λ₂ ∈ Ioo (1/2:ℝ) 1 ∧
    Tendsto rho (𝓝[<] (2:ℝ)) (𝓝 (Λ₂-1/2)) ∧
    Tendsto rate (𝓝[<] (2:ℝ)) (𝓝 (2*Λ₂-1)) ∧
    Tendsto (fun a => 2*power a) (𝓝[<] (2:ℝ)) (𝓝 2) ∧
    Tendsto (fun a => 3-2*rho a) (𝓝[<] (2:ℝ)) (𝓝 (4-2*Λ₂)) := by
  refine ⟨⟨StableHeat.Endpoint1222.half_lt,proposition214.2.2.1⟩,?_⟩
  rw [unique_left_limit gaussian_limit]
  exact ⟨rho_limit,rate_limit,admissible_limits⟩

theorem exponent_for_growth {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hl : Λ a < 1) :
    1 < power a ∧ power a < 10/9 := by
  rw [spectrum_eq ha] at hl
  exact StableHeat.Endpoint1222.growth_exponent ha hl

/-- Theorem 1.2(ii) and the equality of laws stated after Remark 1.3. -/
theorem same_law_separation {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hl : Λ a < 1) {μ : State} (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : Ω → Measure Mark)
      (X Y : Path Ω) (v w : Density Ω),
      IsNoise a P 𝓕 N ∧ Weak a P 𝓕 N μ X v ∧ Weak a P 𝓕 N μ Y w ∧
      P.map (fun z t => X t z) = P.map (fun z t => Y t z) ∧
      0 < ∫ s in Icc (1:ℝ) 3, P.real {z | X s.toNNReal z ≠ Y s.toNNReal z} := by
  obtain ⟨Ω,m,P,hp,F,N,X,Y,v,w,hn,hx,hy,he,hg⟩ := Manuscript.separation ha hl hμ
  exact ⟨Ω,m,P,hp,F,N,X,Y,v,w,hn,(weak_iff hn ha).mpr hx,(weak_iff hn ha).mpr hy,he,hg⟩

/-- A single witness satisfies the two regimes, the spectral equation and
the enclosure. Its uniqueness already follows from the regimes alone. -/
theorem theorem12_and_remark13 :
    ∃ c : ℝ, Regimes.{0} c ∧ (∀ d, Regimes.{0} d → d = c) ∧
    c ∈ Ioo (19/10:ℝ) 2 ∧ Λ c = 1 ∧ (∀ a ∈ Ioo (1:ℝ) 2, Λ a = 1 → a = c) ∧
    1.91668358684080516 < c ∧ c < 1.91668358684080517 := by
  obtain ⟨_,_,c,hc,he,hu,hl,hr⟩ := spectral_and_regimes.{0}
  exact ⟨c,hc,fun _ hd => threshold_unique hd hc,
    ⟨lt_trans (by norm_num : (19/10:ℝ) < 1.91668358684080516) hl,hc.1.2⟩,he,hu,hl,hr⟩

end Manuscript.Stable1222

#print axioms Manuscript.Stable1222.gaussian_limit
#print axioms Manuscript.Stable1222.proposition214
#print axioms Manuscript.Stable1222.remark215
#print axioms Manuscript.Stable1222.exponent_for_growth
#print axioms Manuscript.Stable1222.same_law_separation
#print axioms Manuscript.Stable1222.theorem12_and_remark13
