import checks.SpatialEquation
import checks.StandardMeasures

noncomputable section
namespace StableHeat.Spatial
open Set Real Filter Topology Function MeasureTheory ProbabilityTheory
open Poisson SPDE
open Cut (recenter recenter_mass recenter_eval recenter_lim recenter_ne)
open scoped ENNReal NNReal StableHeat.Restart.Space
variable {a s t r x y z b d ξ : ℝ} {μ ν : SPDE.State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω} {X Y : SPDE.Path Ω}
  {D : Poisson.Field Ω} {f : Mark → ℝ} {φ : ℝ → ℝ} {M V : Ω → ℝ} {positive : Prop}

/-- Spatial covariance for the full localized equation, with a single
map of the original point measure for every solution driven by it. -/
theorem move_solution [SFinite P] (x : ℝ) (h : SPDE.Solution N μ X u) :
    SPDE.Solution (moveNoise x N) (recenter x μ) (path x X) (density x u) := by
  refine ⟨fun t ht => (continuous_recenter x).measurable.comp (h.adapted t ht),
    h.cadlag.mono fun _ hw => hw.continuous_comp (continuous_recenter x),
    h.initial.mono fun _ he => congrArg (recenter x) he,fun _ _ _ => h.nonneg _ _ _,
    shift_pred x h.predictable,h.represents.mono fun _ he => recenter_density he x,?_⟩
  obtain ⟨τ,hτ,hI⟩ := h.equation
  refine ⟨τ,localized x hτ,?_⟩
  intro n φ hφ s hs t ht
  have hp : (∀ y, 0 ≤ φ (y-x)) ↔ (∀ y, 0 ≤ φ y) :=
    ⟨fun h y => by simpa only [add_sub_cancel_right] using h (y+x),fun h _ => h _⟩
  rw [shift_innovation x hφ,shift_integrand,← hp]
  exact move_integral x (hI n _ (shift_smooth x hφ) s hs t ht)

lemma pair_spatial (x : ℝ) (hm : Measurable (fun z : Ω × ℝ => X z.2 z.1)) :
    Measurable (fun z : Ω × ℝ => path x X z.2 z.1) :=
  (continuous_recenter x).measurable.comp hm

omit m in
lemma integral_gap (x : ℝ) (X Y : SPDE.Path Ω) (w : Ω) :
    (∫ s in Icc (1:ℝ) 3,
      (SPDE.eval (path x X s w) (fun _ => 1) - SPDE.eval (path x Y s w) (fun _ => 1))) =
    ∫ s in Icc (1:ℝ) 3,
      (SPDE.eval (X s w) (fun _ => 1) - SPDE.eval (Y s w) (fun _ => 1)) := by
  simp only [eval_one,path_mass]

end StableHeat.Spatial

#print axioms StableHeat.Spatial.move_solution
#print axioms StableHeat.Spatial.pair_spatial
#print axioms StableHeat.Spatial.integral_gap

