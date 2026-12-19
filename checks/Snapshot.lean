import checks.UniformWindows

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
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable {Z : SPDE.Path Ω}
variable {κ : ℕ → ℕ} {q : ℚ} {ψ : ℝ → ℝ} {g' : ℝ → ℝ}

open scoped Classical

def snapshotOf (φ : ℝ → ℝ) (h : SPDE.Slice φ) : SPDE.State :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (φ x)),isFiniteMeasure_withDensity_ofReal h.int.2⟩

def snapshot (φ : ℝ → ℝ) : SPDE.State :=
  if h : SPDE.Slice φ then snapshotOf φ h else 0

lemma snapshot_rep (h : SPDE.Slice φ) : SPDE.Represents (snapshot φ) φ := by
  refine ⟨h.meas,h.nn,?_⟩
  rw [snapshot,dite_eq_left h]
  rfl

lemma snapshot_mass (h : SPDE.Slice φ) (D : Set ℝ) (hd : MeasurableSet D) :
    ((snapshot φ : SPDE.State) : Measure ℝ).real D = ∫ x in D, φ x := by
  rw [measureReal_def,(snapshot_rep h).rep,withDensity_apply _ hd,
    ← ofReal_integral_eq_lintegral_ofReal h.int.integrableOn (ae_of_all _ h.nn),
    ENNReal.toReal_ofReal (integral_nonneg h.nn)]

lemma LimitField.slices (hu : LimitField N μ T u) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂spanTime T, SPDE.Slice (u t w) := by
  filter_upwards [hu.finite] with w hw
  exact hw.prod_right_ae.mono fun t ht => ⟨hu.pred.space _ _,hu.nonneg _ _,ht⟩

lemma snapshot_window (h : SPDE.Slice φ) :
    Tendsto (fun n => SPDE.pair φ (window n)) atTop (𝓝 (SPDE.total φ)) := by
  rw [(snapshot_rep h).total]
  exact (window_initial _).congr' (Eventually.of_forall fun _ => (snapshot_rep h).eval _)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.snapshot_rep
#print axioms Manuscript.Mesh.snapshot_mass
#print axioms Manuscript.Mesh.LimitField.slices
#print axioms Manuscript.Mesh.snapshot_window

