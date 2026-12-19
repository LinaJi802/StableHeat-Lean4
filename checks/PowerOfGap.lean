import checks.FieldReading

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

theorem power_of_gap (ha : 1 < a) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hu : Reading P ℱ u F) (hv : Reading P ℱ V G)
    (hi : Budget P (fun w => ‖F w - G w‖) C) :
    inputPower P a T (ampGap a φ u V) ≤ ENNReal.ofReal (c^a*C) := by
  have hc := rpow_nonneg ((abs_nonneg _).trans (hb 0)) a
  refine power_by_budget (ampGap_pred _ hφ hu.pred hv.pred) hc hi ?_
  filter_upwards [hu.pos,hv.pos,hu.represents,hv.represents] with w h₁ h₂ e₁ e₂
  have hk : Integrable (fun z => c^a * |F w z - G w z|) (strip T) := (((L1.integrable_coeFn (F w)).sub (L1.integrable_coeFn (G w))).abs).const_mul
    (c^a)
  rw [← dist_eq_norm,distance_formula,Loeb.delta,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hk
      (ae_of_all _ fun _ => mul_nonneg hc (abs_nonneg _))]
  refine lintegral_mono_ae ?_
  filter_upwards [h₁,h₂,e₁,e₂] with z hz hz' he he'
  rw [← he,← he']
  exact ENNReal.ofReal_le_ofReal (gap_le ha hb w (hz.trans_eq he.symm) (hz'.trans_eq he'.symm))

theorem power_of_amplitude (ha : 1 < a) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hu : Reading P ℱ u F) (hi : Budget P (fun w => ‖F w‖) C) :
    inputPower P a T (amplitude a φ u) ≤ ENNReal.ofReal (c^a*C) := by
  have he : ampGap a φ u 0 = amplitude a φ u := by
    ext t w x
    simp [ampGap,amplitude_zero (zero_lt_one.trans ha)]
  rw [← he]
  exact power_of_gap ha hφ hb hu (Reading.zero P ℱ T) (by simpa only [sub_zero] using hi)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.power_of_gap
#print axioms Manuscript.Mesh.power_of_amplitude

