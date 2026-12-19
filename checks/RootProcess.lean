import checks.PowerMaximal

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

def tested (a : ℝ) (φ : ℝ → ℝ) (u : SPDE.Density Ω) :=
  linearField (amplitude a φ u)

def cutoff (a d : ℝ) (φ : ℝ → ℝ) (u : SPDE.Density Ω) :=
  weightedJump a d u (fun _ => φ)

lemma cutoff_known (a d) (hφ : Measurable φ) (hu : SPDE.Predictable ℱ u) :
    Known ℱ (cutoff a d φ u) :=
  weightedJump_known a d hu (hφ.comp measurable_snd)

theorem two_processes (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hu : Reading P ℱ u F) (hi : Budget P (fun w => ‖F w‖) C) :
    (∃ I, IntegralOn N (tested a φ u) T I) ∧
    ∀ d ≥ 0, ∃ J, IntegralOn N (cutoff a d φ u) T J := by
  have hp := amplitude_pred a hφ hu.pred
  have he := (power_of_amplitude ha.1 hφ hb hu hi).trans_lt ENNReal.ofReal_lt_top
  exact ⟨controlled_process N ha hT hp he (linearField_known hp) (self_control _ _ _ _),
    fun d hd => controlled_process N ha hT hp he (cutoff_known a d hφ hu.pred)
      (weightedJump_control a T P u _ hd)⟩

theorem second_replacement (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hu : Reading P ℱ u F) (hv : Reading P ℱ V G)
    (hi : IntegralOn N (tested a φ u) T I) (hj : IntegralOn N (tested a φ V) T J)
    (hC : Budget P (fun w => ‖F w - G w‖) C) :
    Budget P (peak (I - J) T) (weakFactor a*c*C^(1/a)) := by
  have hp := ampGap_pred a hφ hu.pred hv.pred
  exact peak_by_power ha hT (integral_gap hi hj) (linearField_known hp) hp
    (self_control _ _ _ _) ((abs_nonneg _).trans (hb 0)) hC.pos
    (power_of_gap ha.1 hφ hb hu hv hC)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cutoff_known
#print axioms Manuscript.Mesh.two_processes
#print axioms Manuscript.Mesh.second_replacement

