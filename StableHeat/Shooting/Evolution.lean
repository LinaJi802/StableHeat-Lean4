import StableHeat.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases

/-!
# Forward flow of a vector field bounded and Lipschitz on each time strip

Local bounds are uniform in the state variable. We obtain a single chosen
flow, its uniqueness and its continuous dependence on the initial state.
-/
noncomputable section
namespace StableHeat.Shooting
open Set Filter Topology Metric Real
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure Regular (F : ℝ → E → E) : Prop where
  cont : ∀ y, Continuous (fun t => F t y)
  bounds : ∀ T ≥ (0:ℝ), ∃ B K : ℝ≥0,
    ∀ t ∈ Icc (-1:ℝ) (T+1), (∀ y, ‖F t y‖ ≤ B) ∧ LipschitzWith K (F t)

namespace Regular
variable {F : ℝ → E → E} (h : Regular F)
include h

theorem onStrip (T : ℝ) (hT : 0 ≤ T) (z : E) :
    ∃ f : ℝ → E, f 0 = z ∧ ContinuousOn f (Icc (-1) (T+1)) ∧
       ∀ t ∈ Ioo (-1) (T+1), HasDerivAt f (F t (f t)) t := by
  obtain ⟨B,K,hs⟩ := h.bounds T hT
  let t₀ : Icc (-1:ℝ) (T+1) := ⟨0, by constructor <;> linarith⟩
  let R : ℝ≥0 := ⟨B*(T+1:ℝ),by positivity⟩
  have pic : IsPicardLindelof F t₀ z R 0 B K := by
    refine ⟨fun t ht => (hs t ht).2.lipschitzOnWith,
      fun v _ => (h.cont v).continuousOn,fun t ht y _ => (hs t ht).1 y,?_⟩
    simp only [t₀,R, sub_zero,zero_sub, neg_neg,NNReal.coe_zero]
    rw [max_eq_left (by linarith)]
    exact le_rfl
  obtain ⟨f,hf,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f,hf,fun t ht => (hd t ht).continuousWithinAt,fun t ht =>
    (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

theorem exists_solution (z : E) :
    ∃ f : ℝ → E, f 0 = z ∧ ∀ t ≥ 0, HasDerivAt f (F t (f t)) t := by
  choose p p0 pc pd using (fun t : ℝ => h.onStrip (max t 0) (le_max_right _ _) z)
  let y := fun t => p t t
  have agree (t s : ℝ) (ht : -1 < t) (hs : t < max s 0 + 1) : y t = p s t := by
    let T := min (max t 0) (max s 0)
    have hT : 0 ≤ T := le_min (le_max_right _ _) (le_max_right _ _)
    have h₁ : Icc (-1:ℝ) (T+1) ⊆ Icc (-1) (max t 0+1) :=
      Icc_subset_Icc_right (add_le_add_left (min_le_left _ _) _)
    have h₂ : Icc (-1:ℝ) (T+1) ⊆ Icc (-1) (max s 0+1) :=
      Icc_subset_Icc_right (add_le_add_left (min_le_right _ _) _)
    obtain ⟨B,K,hK⟩ := h.bounds T hT
    refine ODE_solution_unique_of_mem_Icc (v := F) (K := K) (s := fun _ => univ)
      (fun r hr => (hK r (Ioo_subset_Icc_self hr)).2.lipschitzOnWith)
      (show (0:ℝ) ∈ Ioo (-1) (T+1) by constructor <;> linarith)
      ((pc t).mono h₁) (fun r hr => pd t r
        ⟨hr.1,hr.2.trans_le (add_le_add_left (min_le_left _ _) _)⟩) (fun _ _ => trivial)
      ((pc s).mono h₂) (fun r hr => pd s r
        ⟨hr.1,hr.2.trans_le (add_le_add_left (min_le_right _ _) _)⟩) (fun _ _ => trivial)
      ((p0 t).trans (p0 s).symm) ⟨ht.le, ?_⟩
    unfold T
    rw [← min_add_add_right]
    exact le_min ((le_max_left _ _).trans (by linarith)) hs.le
  refine ⟨y,p0 0, fun t ht => ?_⟩
  have hmem : t ∈ Ioo (-1:ℝ) (max t 0+1) := ⟨by linarith, by linarith [le_max_left t 0]⟩
  have eq : y =ᶠ[𝓝 t] p t := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
    exact agree r t hr.1 hr.2
  rw [eq.eq_of_nhds]
  exact (pd t t hmem).congr_of_eventuallyEq eq

def flow (z : E) : ℝ → E := (h.exists_solution z).choose

@[simp] theorem init (z : E) : h.flow z 0 = z := (h.exists_solution z).choose_spec.1

theorem derivative (z : E) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (h.flow z) (F t (h.flow z t)) t := (h.exists_solution z).choose_spec.2 t ht

theorem unique {y : ℝ → E} (hy : ∀ t ≥ 0, HasDerivAt y (F t (y t)) t)
    (z : E) (hz : y 0 = z) {t : ℝ} (ht : 0 ≤ t) : h.flow z t = y t := by
  obtain ⟨B,K,hK⟩ := h.bounds t ht
  exact ODE_solution_unique_of_mem_Icc_right (v := F) (K := K) (s := fun _ => univ)
    (fun r hr => (hK r ⟨by linarith [hr.1],by linarith [hr.2]⟩).2.lipschitzOnWith)
    (fun r hr => (h.derivative z r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (h.derivative z r hr.1).hasDerivWithinAt) (fun _ _ => trivial)
    (fun r hr => (hy r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (hy r hr.1).hasDerivWithinAt) (fun _ _ => trivial)
    ((h.init z).trans hz.symm) (right_mem_Icc.mpr ht)

theorem continuous_init (t : ℝ) (ht : 0 ≤ t) : Continuous (fun z => h.flow z t) := by
  obtain ⟨B,K,hK⟩ := h.bounds t ht
  have hp : 0 ≤ exp (K * (t-0)) := (exp_pos _).le
  refine (show LipschitzWith ⟨_,hp⟩ (fun z => h.flow z t) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [mul_comm]
  exact dist_le_of_trajectories_ODE_of_mem (v := F) (K := K) (s := fun _ => univ)
    (fun r hr => (hK r ⟨by linarith [hr.1],by linarith [hr.2]⟩).2.lipschitzOnWith)
    (fun r hr => (h.derivative z r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (h.derivative z r hr.1).hasDerivWithinAt) (fun _ _ => trivial)
    (fun r hr => (h.derivative w r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (h.derivative w r hr.1).hasDerivWithinAt) (fun _ _ => trivial)
    (by rw [h.init,h.init]) t (right_mem_Icc.mpr ht)

end Regular
end StableHeat.Shooting
