import checks.EndpointComparison
import StableHeat.Paper.Equation
import StableHeat.WeakLp.Power

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}

def movingSource (a : ℝ) (u : SPDE.Density Ω) (f : SPDE.Surface) (s t : ℝ) :
    Poisson.Field Ω := fun w p =>
  if p.1 ∈ Ioc s t then f p.1 p.2.1 * Dynkin.root a (u p.1 w p.2.1) * p.2.2 else 0

omit m in
lemma source_fixed (a : ℝ) (u : SPDE.Density Ω) (φ : ℝ → ℝ) (s t : ℝ) :
    movingSource a u (fun _ => φ) s t = Joint.source a u φ s t := rfl

omit m in
lemma source_bound (a : ℝ) (u : SPDE.Density Ω) (w p)
    (hf : ∀ r ∈ Ioc s t, ∀ y, |f r y| ≤ B) :
    Poisson.toll (movingSource a u f s t w p) ≤
      Poisson.toll (Joint.source a u (fun _ => B) s t w p) := by
  refine κ_mono (abs_nonneg _) ?_
  unfold movingSource Joint.source shape panel
  split
  next hp =>
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hf _ hp _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
  exact le_rfl

omit m in
lemma moving_limit {F : ℕ → SPDE.Surface}
    (a : ℝ) (u : SPDE.Density Ω) (w p)
    (hf : ∀ r ∈ Ioc s t, ∀ y, Tendsto (fun n => F n r y) atTop (𝓝 (f r y))) :
    Tendsto (fun n => movingSource a u (F n) s t w p) atTop (𝓝 (movingSource a u f s t w p)) := by
  by_cases h : p.1 ∈ Ioc s t
  · simp only [movingSource,ite_eq_left h]
    exact ((hf _ h _).mul_const _).mul_const _
  simp [movingSource,h]

omit [IsProbabilityMeasure P] in
lemma toll_integrable (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (t B) :
    ∀ᵐ w ∂P, Integrable (fun p => Poisson.toll (Joint.source a u (fun _ => B) s t w p))
      (intensity a) := by
  have hX : Paper.Process P ℱ μ X u :=
    ⟨hx.adapted,hx.cadlag,hx.initial,hx.nonneg,hx.predictable,hx.represents⟩
  filter_upwards [(hX.restrict t).panel_mass] with w hw
  exact (shape_bound ha hs measurable_const (fun _ => le_refl |B|)
    (hx.predictable.section w) (fun _ => hx.nonneg _ _ _) (hw t le_rfl).int).int

end Details

end Manuscript

#print axioms Manuscript.Details.source_fixed
#print axioms Manuscript.Details.source_bound
#print axioms Manuscript.Details.moving_limit
#print axioms Manuscript.Details.toll_integrable

