import StableHeat.Loeb.Read
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
namespace StableHeat.Restart.Space
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open TopologicalSpace
open scoped BoundedContinuousFunction
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- A countable determining family for finite measures on the state
and mark spaces. Use the compact-open topology before clipping. -/
def clipTest (k : ℕ) (g : C(E,ℝ)) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max (-(k:ℝ)) (min k (g x)),by fun_prop⟩ (2*k) (by
      intro x y
      dsimp
      rw [Real.dist_eq,abs_le]
      have hx := max_le (show -(k:ℝ) ≤ k by linarith) (min_le_left (k:ℝ) (g x))
      have hy := max_le (show -(k:ℝ) ≤ k by linarith) (min_le_left (k:ℝ) (g y))
      constructor <;> linarith [le_max_left (-(k:ℝ)) (min k (g x)),
        le_max_left (-(k:ℝ)) (min k (g y))])

def test (i : ℕ × ℕ) : E →ᵇ ℝ :=
  clipTest i.1 ((exists_dense_seq C(E,ℝ)).choose i.2)

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
lemma clip_bound (k : ℕ) (g : C(E,ℝ)) (x) : ‖clipTest k g x‖ ≤ (k:ℝ) := by
  change ‖max (-(k:ℝ)) (min k (g x))‖ ≤ (k:ℝ)
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩

lemma dense_test (f : E →ᵇ ℝ) :
    ∃ u : ℕ → ℕ × ℕ, ∀ μ : FiniteMeasure E,
      Tendsto (fun n => Loeb.readTest (test (u n)) μ) atTop (𝓝 (Loeb.readTest f μ)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖f‖
  let g := (exists_dense_seq C(E,ℝ)).choose
  have hd : DenseRange g := (exists_dense_seq C(E,ℝ)).choose_spec
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hd f.toContinuousMap)
  choose l hl using hv
  refine ⟨fun n => (k,l n),fun μ => ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => (k:ℝ))
    (fun n => (test (k,l n) : E →ᵇ ℝ).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => clip_bound _ _ x)
  refine ae_of_all _ fun x => ?_
  have hx : |f x| ≤ (k:ℝ) := (f.norm_coe_le_norm x).trans hk.le
  have hy := (continuous_eval_const (F := C(E,ℝ)) x).continuousAt.tendsto.comp ht
  have hu : Tendsto (fun n => max (-(k:ℝ)) (min k (v n x))) atTop
      (𝓝 (max (-(k:ℝ)) (min k (f x)))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.min hy)
  rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1] at hu
  exact hu.congr' (Eventually.of_forall fun n => by rw [←hl n];rfl)

theorem determines {μ ν : FiniteMeasure E}
    (he : ∀ i, Loeb.readTest (test i) μ = Loeb.readTest (test i) ν) : μ = ν := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  obtain ⟨u,hu⟩ := dense_test f
  exact tendsto_nhds_unique ((hu μ).congr' (Eventually.of_forall fun n => he _)) (hu ν)

end StableHeat.Restart.Space

#print axioms StableHeat.Restart.Space.dense_test
#print axioms StableHeat.Restart.Space.determines

