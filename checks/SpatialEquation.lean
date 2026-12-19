import checks.SpatialIntegral
import checks.SpatialState

noncomputable section
namespace StableHeat.Spatial
open Set Real Filter Topology Function MeasureTheory ProbabilityTheory
open Poisson SPDE
open Cut (recenter recenter_mass recenter_eval recenter_lim recenter_ne)
open scoped ENNReal NNReal
variable {a s t r x y z b d ξ : ℝ} {μ ν : SPDE.State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω} {X Y : SPDE.Path Ω}
  {D : Poisson.Field Ω} {f : Mark → ℝ} {φ : ℝ → ℝ} {M V : Ω → ℝ} {positive : Prop}

def path (x : ℝ) (X : SPDE.Path Ω) (t : ℝ) (w : Ω) := recenter x (X t w)
def density (x : ℝ) (u : SPDE.Density Ω) (t : ℝ) (w : Ω) (y : ℝ) := u t w (y+x)

lemma shift_pred (x : ℝ) (hu : Predictable ℱ u) : Predictable ℱ (density x u) := by
  let _ := pred ℱ
  unfold Predictable at hu
  exact hu.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))

omit m in
lemma path_mass (x : ℝ) (X : SPDE.Path Ω) (t w) : mass (path x X t w) = mass (X t w) :=
  congrArg (fun s : ℝ≥0 => (s:ℝ)) (recenter_mass x (X t w))

omit m in
lemma shift_innovation (x : ℝ) (h : SPDE.Test φ) (X : SPDE.Path Ω) (σ : Ω → ℝ) (s t) :
    innovation (path x X) φ σ s t = innovation X (fun y => φ (y-x)) σ s t := by
  funext w
  simp only [innovation,drift,path,shift_lap,recenter_eval x _ h.1.continuous.measurable,
    recenter_eval x _ h.smooth.lap_cont.measurable]
  rfl

omit m in
lemma shift_integrand (x a) (u : SPDE.Density Ω) (φ : ℝ → ℝ) (σ : Ω → ℝ) (s t) :
    integrand a (density x u) φ σ s t =
      moveField x (integrand a u (fun y => φ (y-x)) σ s t) := by
  funext w p
  simp [moveField,integrand,density,shift]

lemma localized (x : ℝ) {τ : ℕ → Ω → ℝ} (h : Localization P ℱ X τ) :
    Localization P ℱ (path x X) τ := by
  refine ⟨h.stopping,h.bounds,h.increasing,h.exhaust,?_⟩
  simpa only [path_mass] using! (show ∀ n : ℕ, ∀ᵐ w ∂P,
    (∫ r in Ioc 0 (τ n w), mass (X r w)) ≤ n from h.control)

end StableHeat.Spatial

#print axioms StableHeat.Spatial.shift_pred
#print axioms StableHeat.Spatial.path_mass
#print axioms StableHeat.Spatial.shift_innovation
#print axioms StableHeat.Spatial.shift_integrand
#print axioms StableHeat.Spatial.localized

