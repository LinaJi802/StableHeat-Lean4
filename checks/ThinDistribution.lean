import checks.ThinAverage

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)

def threshold (a B ξ : ℝ) := if ξ ≤ B then ξ^(1+Qr a)/B else ξ^Qr a

lemma threshold_nn (a) (hB : 0 < B) (hξ : 0 < ξ) : 0 ≤ threshold a B ξ := by
  unfold threshold
  split <;> positivity

theorem thin_distribution (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (T) :
    ∃ K > 0, ∀ (B : ℝ), 0 < B → ∀ h > 0, ∀ ξ ≥ h^γ a,
      Budget (zone θ P τ T) (thin u v h ξ B) (K*threshold a B ξ) := by
  obtain ⟨C,hC,E,hE,hg⟩ := uniform_density hx hy ha hτ T
  have hp := area_nn θ τ T
  let K := √6*area θ τ T*C+area θ τ T*E+1
  have h₁ : √6*area θ τ T*C ≤ K := by unfold K; nlinarith
  have h₂ : area θ τ T*E ≤ K := by
    unfold K
    linarith [show 0 ≤ √6*area θ τ T*C by positivity]
  refine ⟨K,by unfold K; positivity,fun B hB h hh ξ ht => ?_⟩
  have hξ := (rpow_pos_of_pos hh _).trans_le ht
  have hf := thin_zone θ hx hy hE hg hξ hh B
  refine ⟨hf.nn,hf.int,?_⟩
  unfold threshold
  split
  · have ht' := thin_average θ hx hy hC hg hh ht hB
    refine (ht'.1.trans ht'.2).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity)) hB.le
  refine hf.le.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem U_piecewise (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (T) :
    ∃ K > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.δ → ∀ ξ ≥ q.δ,
      thinAverage θ P τ T u v h ξ q.B ≤ K * (if ξ ≤ q.B then ξ^(1+Qr a)/q.B else ξ^Qr a) := by
  obtain ⟨K,hK,hk⟩ := thin_distribution θ hx hy ha hτ T
  exact ⟨K,hK,fun t h hh he ξ ht => (hk t.B t.B_pos h hh ξ (he.trans ht)).le⟩

end Details

end Manuscript

#print axioms Manuscript.Details.threshold_nn
#print axioms Manuscript.Details.thin_distribution
#print axioms Manuscript.Details.U_piecewise
