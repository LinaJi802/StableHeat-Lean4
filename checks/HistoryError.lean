import checks.DelayedProcesses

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

theorem history_error (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hu : Reading P ℱ u F) (hp : PastField ℱ F) (hm : Measurable F)
    (he : Integrable (fun w => ‖F w‖) P)
    (hi : IntegralOn N (tested a φ u) T I)
    (hj : IntegralOn N (tested a φ (historyAverage l F)) T J) :
    Budget P (peak (I-J) T)
      (weakFactor a*c*(∫ w, ‖F w - delayed l (F w)‖ ∂P)^(1/a)) :=
  second_replacement ha hT hφ hb hu (reading_average hp hu.pos _) hi hj
    (error_budget _ hm he)

theorem history_error_limit (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hu : Reading P ℱ u F) (hp : PastField ℱ F) (hm : Measurable F)
    (he : Integrable (fun w => ‖F w‖) P)
    (hi : IntegralOn N (tested a φ u) T I)
    {Z : ℕ → ℝ → Ω → ℝ}
    (hj : ∀ l, IntegralOn N (tested a φ (historyAverage l F)) T (Z l)) :
    Tendsto (fun l => ∫ w, peak (I-Z l) T w ∂P) atTop (𝓝 0) := by
  have h₀ := zero_lt_one.trans ha.1
  have h := ((mean_limit hm he).rpow_const_nhds_zero
    (by positivity : 0 < 1/a)).const_mul (weakFactor a*c)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun l => integral_nonneg (peak_nonneg _ _))
    (fun l => (history_error ha hT hφ hb hu hp hm he hi (hj l)).le)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.history_error
#print axioms Manuscript.Mesh.history_error_limit

