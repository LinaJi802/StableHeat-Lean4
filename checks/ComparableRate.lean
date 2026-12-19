import checks.SharpScaling
import checks.ComparisonScales

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C H L b k ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
open Geometric Jump.Tune
variable {d : ℝ → ℝ}

theorem comparable_exact (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hL : 1 ≤ L)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (E : Ground a) :
    ∃ C > 0, ∀ H > 0, ∀ h ∈ Icc (b*H) H,
      ENNReal.ofReal (window θ T P τ a hL u v H h) ≤
        ENNReal.ofReal (h^(Lambda a-1)) *
          (ENNReal.ofReal ε + ENNReal.ofReal C*Geometric.I θ P τ T E u v h) := by
  have hk : 1 ≤ L/b^γ a := (one_le_div (rpow_pos_of_pos hb.1 _)).mpr
    ((rpow_le_one hb.1.le hb.2 (gamma_pos ha).le).trans hL)
  have hp := zero_lt_one.trans_le hL
  let m₀ := (2*L)^(a-1)
  have h₀ : 0 < m₀ := by unfold m₀; positivity
  obtain ⟨C,hC,hc⟩ := strict_average θ T hx hy ha E hτ hk (div_pos he h₀)
  obtain ⟨K,_,hK⟩ := R_budget_direct θ T hx hy ha hτ
  refine ⟨m₀*C,mul_pos h₀ hC,fun r hr t ht => ?_⟩
  have ht' := (mul_pos hb.1 hr).trans_le ht.1
  have hi := (hK (atH a hL r) t ht' ((atH_unit ha hL
    (show t ∈ Ioc 0 r from ⟨ht',ht.2⟩)).trans (atH a hL r).dB)).int
  have hl := sharp_scale (atH a hL r) hx hy ha hτ.le ht' hi (cut_large ha hL hr hb.1 ht.1)
  refine hl.trans (mul_le_mul_right ?_ _)
  refine (mul_le_mul_right (hc t ht') (ENNReal.ofReal m₀)).trans_eq ?_
  rw [mul_add,← ENNReal.ofReal_mul h₀.le,mul_div_cancel₀ _ h₀.ne',← mul_assoc,
    ← ENNReal.ofReal_mul h₀.le]

end Details

end Manuscript

#print axioms Manuscript.Details.comparable_exact
