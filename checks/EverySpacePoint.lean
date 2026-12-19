import checks.OrderedTerminal
import StableHeat.Joint.Probe
import StableHeat.End.Recover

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

lemma ordered_profiles_ae (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (ht : 0 < T)
    (hh : h ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ᵐ x, M h x (X T ω) = M h x (Y T ω) := by
  have hv := (integral_eq_zero_iff_of_nonneg (normAt_nn T X Y T h)
    (distance_budget T hx hy ht.le hh.1).int).mp (terminal_zero hx hy hinc ha hl ht hh)
  filter_upwards [hv] with ω he
  let f := fun x => |M h x (X T ω)-M h x (Y T ω)|
  have hu : (∫ x, omega T (T+h) x * f x) = 0 := (weighted _ _ f).symm.trans he
  have hi := (weight_int T (T+h) f).mp (norm_budget T X Y T hh.1 ω).int
  have hk := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (omega_pos _ _ x).le (show 0 ≤ f x from abs_nonneg _)) hi).mp hu
  filter_upwards [hk] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (omega_pos _ _ _).ne'))


theorem ordered_profiles (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (ht : 0 < T)
    (hh : h ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ w ∂P, ∀ x, M h x (X T w) = M h x (Y T w) := by
  filter_upwards [ordered_profiles_ae hx hy hinc ha hl ht hh] with w hw
  exact congrFun (((Joint.M_space hh.1 (X T w)).ae_eq_iff_eq volume
    (Joint.M_space hh.1 (Y T w))).mp hw)

theorem ordered_mesh (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (ht : 0 < T) :
    ∀ᵐ w ∂P, ∀ n : ℕ, 2 ≤ n → ∀ x, M (1/(n:ℝ)) x (X T w) = M (1/(n:ℝ)) x (Y T w) := by
  apply ae_all_iff.mpr
  intro n
  by_cases hn : 2 ≤ n
  · have hp : (1:ℝ) < (n:ℝ) := by exact_mod_cast show 1 < n by omega
    have hh : 1/(n:ℝ) ∈ Ioc (0:ℝ) 1 := by
      have hn' := zero_lt_one.trans hp
      exact ⟨one_div_pos.mpr hn',((div_lt_one hn').mpr hp).le⟩
    exact (ordered_profiles hx hy hinc ha hl ht hh).mono fun _ hw _ => hw
  · exact ae_of_all _ fun _ h => (hn h).elim

end Details

end Manuscript

#print axioms Manuscript.Details.ordered_profiles_ae
#print axioms Manuscript.Details.ordered_profiles
#print axioms Manuscript.Details.ordered_mesh

