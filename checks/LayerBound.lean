import checks.SourceLayers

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
variable {δ z K : ℝ}

theorem source_layer_integral (θ : Measure ℝ) [IsFiniteMeasure θ] (T)
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ K > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.δ →
      Budget (zone θ P τ T) (q.sourceₛ a h u v) (K*q.δ^a*tierIntegral a q.δ q.B) ∧
      K*q.δ^a*tierIntegral a q.δ q.B ≤ (K*tierConstant a)*q.δ^a*q.B^tailExp a := by
  obtain ⟨K,hK,hk⟩ := thin_distribution θ hx hy ha hτ T
  have h₁ := sub_pos.mpr ha.1
  refine ⟨(a-1)*K,by positivity,fun t h hh he => ?_⟩
  have hd := t.dp
  have hf := integrate_cutoffs hx hy ha hd t.dB hK
    (τ := τ) (T := T) (θ := θ) (h := h) (fun ξ hξ => hk t.B t.B_pos h hh ξ (he.trans hξ))
  have hs := hf.scale (by positivity : 0 ≤ (a-1)*t.δ^a)
  constructor
  · refine (hs.bigger (show _ ≤ (a-1)*K*t.δ^a*tierIntegral a t.δ t.B from le_of_eq (by ring))).mono
      (t.msourceₛ _ hx.predictable hy.predictable measurable_id' measurable_const) ?_ ?_
    · exact ae_of_all _ fun _ => t.source_nn a hh (hx.nonneg _ _) (hy.nonneg _ _) _
    exact ae_of_all _ fun _ => source_by_layers t hx hy ha.1 hh _
  exact (mul_le_mul_of_nonneg_left (tier_bound ha hd t.dB)
    (by positivity : 0 ≤ (a-1)*K*t.δ^a)).trans_eq (by ring)

theorem source_layer_budget (θ : Measure ℝ) [IsFiniteMeasure θ] (T)
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ K > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.δ →
      Budget (zone θ P τ T) (q.sourceₛ a h u v) (K*q.sourceScale a) := by
  obtain ⟨K,hK,hk⟩ := source_layer_integral θ T hx hy ha hτ
  refine ⟨K*tierConstant a,mul_pos hK (tier_pos ha),fun t h hh he => ?_⟩
  obtain ⟨hl,hr⟩ := hk t h hh he
  exact hl.bigger (hr.trans_eq (by rw [Tune.sourceScale,mul_assoc]))

end Details

end Manuscript

#print axioms Manuscript.Details.source_layer_integral
#print axioms Manuscript.Details.source_layer_budget
