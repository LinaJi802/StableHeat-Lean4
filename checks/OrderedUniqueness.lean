import checks.EverySpacePoint
import StableHeat.Unique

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

theorem recover_mesh {μ ν : State} (he : ∀ n : ℕ, 2 ≤ n →
    ∀ x, M (1/(n:ℝ)) x μ = M (1/(n:ℝ)) x ν) : μ = ν := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have hf : Heat.BB f := ⟨f.continuous.measurable,‖f‖,fun x => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x⟩
  apply tendsto_nhds_unique_of_eventuallyEq (recover μ hf f.continuous) (recover ν hf f.continuous)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hx := he (n+1) (by omega) x
  rw [Nat.cast_add,Nat.cast_one] at hx
  exact congrArg (f x * ·) hx

theorem ordered_state (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (ht : 0 ≤ T) : X T =ᵐ[P] Y T := by
  rcases ht.eq_or_lt with rfl|ht
  · filter_upwards [hx.initial,hy.initial] with w hu hv
    exact hu.trans hv.symm
  exact (ordered_mesh hx hy hinc ha hl ht).mono fun _ hw => recover_mesh hw

theorem ordered_unique (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (μ : State) :
    SPDE.UniqueAt.{u} a μ := by
  intro Ω m P hP ℱ N X Y u v hx hy
  exact SPDE.of_fixed_times hx.cadlag hy.cadlag fun _ ht =>
    ordered_state hx hy (fun q _ _ => increments_by_integration q hx hy ha) ha hl ht

end Details

end Manuscript

#print axioms Manuscript.Details.recover_mesh
#print axioms Manuscript.Details.ordered_state
#print axioms Manuscript.Details.ordered_unique

