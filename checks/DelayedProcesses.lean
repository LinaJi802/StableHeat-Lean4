import checks.RootProcess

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
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable [IsProbabilityMeasure P]

lemma delayed_mass (l : ℕ) (X : Lone T) : ‖delayed l X‖ ≤ ‖X‖ := by
  simpa only [delayed_zero,dist_zero_right] using delayed_contract l X 0

omit [IsProbabilityMeasure P] in
lemma delayed_budget (l : ℕ) (hm : Measurable F) (hi : Budget P (fun w => ‖F w‖) C) :
    Budget P (fun w => ‖delayed l (F w)‖) C :=
  hi.mono (((delayed_cont l).measurable.comp hm).norm)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => delayed_mass _ _)

omit [IsProbabilityMeasure P] in
lemma error_budget (l : ℕ) (hm : Measurable F) (hi : Integrable (fun w => ‖F w‖) P) :
    Budget P (fun w => ‖F w - delayed l (F w)‖)
      (∫ w, ‖F w - delayed l (F w)‖ ∂P) := by
  refine ⟨ae_of_all _ (fun _ => norm_nonneg _),?_,le_rfl⟩
  have h : Measurable (fun w => ‖F w - delayed l (F w)‖) :=
    (continuous_id'.sub (delayed_cont l)).norm.measurable.comp hm
  refine (hi.const_mul 2).mono' h.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_norm,← dist_eq_norm,dist_comm]
  exact delayed_bound _ _

theorem delayed_process (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hp : PastField ℱ F) (hm : Measurable F) (hn : ∀ᵐ w ∂P, Positive (F w))
    (hi : Integrable (fun w => ‖F w‖) P) (l) :
    ∃ J, IntegralOn N (tested a φ (historyAverage l F)) T J :=
  (two_processes N ha hT hφ hb (reading_average hp hn l)
    (delayed_budget l hm (C := ∫ w, ‖F w‖ ∂P)
      ⟨ae_of_all _ fun _ => norm_nonneg _,hi,le_rfl⟩)).1

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.delayed_mass
#print axioms Manuscript.Mesh.delayed_budget
#print axioms Manuscript.Mesh.error_budget
#print axioms Manuscript.Mesh.delayed_process

