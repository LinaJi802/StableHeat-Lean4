import checks.DampingRange
import checks.ComparisonScales

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)
open Bands Jump.Tune

def fixedGap (T : ℝ) (P : Measure Ω) (X Y : SPDE.Path Ω) (b a : ℝ)
    (μ : State) (τ : ℝ) :=
  distance T P X Y T b - shortTime a T μ τ

def edgeCost (a H : ℝ) := H^γ a * (∫ x, ‖SPDE.ψ x‖)

lemma edge_gap (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) (hb : b ∈ Ioc (0:ℝ) 1)
    (hL : 1 ≤ L) (hH : H ∈ Ioc (0:ℝ) b) (hr : r ∈ Ioc (0:ℝ) H) :
    fixedGap T P X Y b a μ τ - edgeCost a H ≤ deltaF (atH a hL H) τ T P X Y r := by
  let q := atH a hL H
  have hu := terminal_comparison q hx hy (hτ.le.trans ht) hb
    (show r ∈ Ioc (0:ℝ) b from ⟨hr.1,hr.2.trans hH.2⟩)
  have hv := uniform_score q hx hy ha hτ.le hr.1 (add_le_add ht (hr.2.trans (hH.2.trans hb.2)))
  have he : q.δ = H^γ a := atH_δ _ _ hH.1
  change _ ≤ deltaF q τ T P X Y r
  rw [fixedGap,edgeCost,← he,deltaF]
  linarith only [hu.1,hu.2,hv]

theorem gap_average (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) (hl : 1 ≤ Lambda a)
    (hb : b ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∀ {L : ℝ} (hL : 1 ≤ L), ∀ H ∈ Ioc (0:ℝ) b,
      fixedGap T P X Y b a μ τ - edgeCost a H ≤
        ((∫ h in Ioc 0 H, (atH a hL H).residual C T a P τ u v h)/H) / dampingFloor a := by
  obtain ⟨C,hC,hc⟩ := layer_average hx hy hinc ha hτ ht hl
  refine ⟨C,hC,fun {L} hL H hH => ?_⟩
  have h₁ : H ∈ Ioc (0:ℝ) 1 := ⟨hH.1,hH.2.trans hb.2⟩
  let q := atH a hL H
  have hi := hinc q hτ.le ht
  have he := residual_budget_direct T hx hy ha hτ hl hL h₁ hC.le
  have hw := damping_range ha hL hH.1
  have hj := damping_mul q ha hH.1 (hi.input.mono_set (Ioc_subset_Ioc_right h₁.2))
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ((dampingFloor_pos _).le.trans (hw H ⟨hH.1.le,le_rfl⟩).1)) (hi.pos H h₁)
  have hz := (hc hL H h₁).trans (add_le_of_nonpos_left hn)
  have hu := normalize hH.1 (dampingFloor_pos a) (damping_int q ha hH.1)
    (fun r hr => hw r ⟨hr.1.le,hr.2⟩) hj he.nn he.int
    (fun _ hr => edge_gap hx hy ha hτ ht hb hL hH hr) hz
  exact hu.1.trans hu.2

end Details

end Manuscript

#print axioms Manuscript.Details.edge_gap
#print axioms Manuscript.Details.gap_average

