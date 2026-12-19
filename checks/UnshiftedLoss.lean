import checks.RestrictedJumpSum

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid

lemma start_continuous (E : Geometric.Ground a) (T x : ℝ) (μ η : State) :
    Tendsto (fun ε => ENNReal.ofReal (startPsi E T x ε μ η)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (√(rayStart E T x μ * rayStart E T x η)))) := by
  have hh : Continuous (fun ε => ENNReal.ofReal (startPsi E T x ε μ η)) := by
    unfold startPsi psi
    exact ENNReal.continuous_ofReal.comp (((continuous_const.add continuous_id').mul
      (continuous_const.add continuous_id')).sqrt)
  simpa only [startPsi,psi,add_zero] using
    ((hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

theorem unshifted_loss (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 < T) :
    (1/2:ℝ≥0∞) * (∫⁻ w, activeSum E T x X Y w ∂P) ≤
        liminf (expectedJumps P E T x X Y) (𝓝[>] 0) ∧
    liminf (expectedJumps P E T x X Y) (𝓝[>] 0) ≤
        ENNReal.ofReal (√(rayStart E T x μ * rayStart E T x η)) := by
  constructor
  · rw [← lintegral_const_mul' _ _ (by finiteness)]
    simp_rw [← active_sum]
    exact fatou_jumps hx hy ha E x hT
  refine (liminf_le_liminf ?_).trans (start_continuous E T x μ η).liminf_eq.le
  filter_upwards [self_mem_nhdsWithin] with e he
  exact open_bound hx hy ha E x hT he

theorem zero_bound (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (hT : 0 < T) :
    expectedJumps P E T x X Y 0 ≤ ENNReal.ofReal (√(rayStart E T x μ * rayStart E T x η)) :=
  (fatou_jumps hx hy ha E x hT).trans (unshifted_loss hx hy ha E x hT).2

end Details

end Manuscript

#print axioms Manuscript.Details.start_continuous
#print axioms Manuscript.Details.unshifted_loss
#print axioms Manuscript.Details.zero_bound

