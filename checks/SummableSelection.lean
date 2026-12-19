import checks.PredictableAverage
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}

lemma summable_sections {E : Type*} [NormedAddCommGroup E] {Y : ℕ → Ω → E}
    (hi : ∀ n, Integrable (Y n) P)
    (hs : Summable (fun n => ∫ w, ‖Y n w‖ ∂P)) :
    ∀ᵐ w ∂P, Summable (fun n => ‖Y n w‖) := by
  refine summable_norm_of_tsum_eLpNorm_ne_top (le_refl 1) ?_
  have he (n) : eLpNorm (Y n) 1 P = ENNReal.ofReal (∫ w, ‖Y n w‖ ∂P) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
  exact ENNReal.ofReal_ne_top

lemma summable_selection (hm : Measurable F) (hi : Integrable (fun w => ‖F w‖) P) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ w ∂P, Summable (fun n => ‖F w - delayed (k n) (F w)‖) := by
  obtain ⟨k,hk,h⟩ := extraction_forall_of_eventually
    (P := fun n l => (∫ w, ‖F w - delayed l (F w)‖ ∂P) < (1/2:ℝ)^n)
    (fun n => (mean_limit hm hi).eventually (gt_mem_nhds (by positivity)))
  refine ⟨k,hk,summable_sections (Y := fun n w => F w - delayed (k n) (F w)) ?_
    (.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (h n).le) summable_geometric_two)⟩
  intro n
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  refine (hi.const_mul 2).mono'
    (((continuous_id'.sub (delayed_cont (T := T) (k n))).measurable).comp hm).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [← dist_eq_norm,dist_comm]
  exact delayed_bound _ _

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.summable_sections
#print axioms Manuscript.Mesh.summable_selection

