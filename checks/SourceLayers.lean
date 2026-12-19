import checks.HeatLayer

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

omit m in
lemma layer_at (ha : 1 < a) (hh : 0 < h) (p : Site Ω)
    (hp : q.B ≤ Aₛ u v h p) (y : ℝ) (hz : 0 ≤ totalAt u v p y) :
    heatTest h p.1 y*dust a q.δ (totalAt u v p y) ≤
      (a-1)*q.δ^a * ∫ ξ in Ioi q.δ, layerHeat u v h a q.B p (ξ,y) := by
  have he : (fun ξ => layerHeat u v h a q.B p (ξ,y)) =
      fun ξ => heatTest h p.1 y*(ξ^(-a)*bandInd ξ (totalAt u v p y)) := by
    ext ξ
    rw [layerHeat,thinKernel,ite_eq_left hp]
    ring
  rw [he,integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (dust_integral ha q.dp hz) (heat_pos hh _ _).le

omit [IsProbabilityMeasure P] in
theorem source_by_layers (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : 1 < a) (hh : 0 < h) (p : Site Ω) :
    q.sourceₛ a h u v p ≤ (a-1)*q.δ^a * cutIntegral u v h q.δ a q.B p := by
  change q.source a h p.1 (localDensity u p) (localDensity v p) ≤ _
  rw [Tune.source]
  split
  next hp =>
    have hi := layer_integrable hx.predictable hy.predictable ha hh q.dp p q.B
    rw [layer_swap hx.predictable hy.predictable ha hh q.dp,← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hi.integral_prod_right.const_mul _) ?_
    · exact ae_of_all _ fun _ => mul_nonneg (heat_pos hh _ _).le (dust_nn _ q.dp.le
        (add_nonneg (hx.nonneg _ _ _) (hy.nonneg _ _ _)))
    exact ae_of_all _ fun _ => layer_at q ha hh p hp _
      (add_nonneg (hx.nonneg _ _ _) (hy.nonneg _ _ _))
  next hp =>
    change ¬q.B ≤ Aₛ u v h p at hp
    simp [cutIntegral,thin_formula,hp]

end Details

end Manuscript

#print axioms Manuscript.Details.layer_at
#print axioms Manuscript.Details.source_by_layers
