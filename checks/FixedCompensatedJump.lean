import checks.CompensatedSplit
import checks.ClippedMartingale

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}
open SPDE.Dynkin Jump
variable {Y : SPDE.Path Ω} {v : SPDE.Density Ω} {T ε : ℝ}
open Growth.Sampling Growth.Sampling.Quadratic
variable (q : Jump.Tune)

/-- The actual predictable, weighted jump increment of the shifted score.
The splitting threshold uses the linear majorant. The conclusion holds
for every version of the compensated integral on this horizon. -/
theorem fixed_compensated_jump (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) (hh : 0 < h) (x) (he : 0 ≤ ε) :
    let H := staticInput a h x 3 u v
    let F := curry (fixedJump q a T h x ε X Y u v)
    inputPower P a T H < ∞ ∧ SplitCost P a T F H ∧
    (∃ I, IntegralOn N F T I) ∧
    ∀ I, IntegralOn N F T I →
      Martingale (fun r : ℝ≥0 => I (min (r : ℝ) T)) (HalfLine.shorten ℱ) P ∧
      (∀ s ∈ Icc 0 T, Integrable (I s) P ∧ (∫ w, I s w ∂P) = 0) ∧
      (∀ l > 0, P.real {w | l < peak I T w} ≤ min 1 (4^a*l^(-a)*(inputPower P a T H).toReal)) ∧
      Integrable (peak I T) P ∧
      (∫ w, peak I T w ∂P) ≤ (1+4^a/(a-1))*(inputPower P a T H).toReal^(1/a) := by
  have hp := static_predictable hx.predictable hy.predictable a h x 3
  have hi := static_input hx hy ha.1 hT hh x (by norm_num : (0:ℝ) ≤ 3)
  have hf := fixed_known q hx hy ha T h x ε
  have hb := fixed_control q hx hy T hh x he
  have hc := finite_cost ha hp hi hf hb
  refine ⟨hi,controlled_split ha hp hi hf hb,controlled_process N ha hT hp hi hf hb,?_⟩
  intro I hI
  exact ⟨process_martingale hc hI hT, fun s hs => (process_centered hc hI hs).2,
    fun _ hl => hI.tail ha hT hp hi hf hb hl,hI.mean ha hT hp hi hf hb⟩

end Details

end Manuscript

#print axioms Manuscript.Details.fixed_compensated_jump

