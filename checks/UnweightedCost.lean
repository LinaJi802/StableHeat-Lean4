import checks.VanishingReplacements
import checks.FirstHitInequality
import StableHeat.Atoms.Cut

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
variable [IsProbabilityMeasure P]

variable {E : Set Ω} {g₀ : ℝ → ℝ} {w₀ : Ω} {b₀ : ℝ}

def bare (R : Rain a P ℱ) (d : ℝ) (μ : SPDE.State) :=
  missing a d (fun _ => 1) (R.field d μ)

lemma bare_known (R : Rain a P ℱ) (d μ) : Known ℱ (bare R d μ) :=
  missing_known _ _ measurable_const (R.field_pred _ _)

lemma bare_square (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) :
    MemLp (uncurry (segmentField (bare R d μ) 0 T)) 2 (P.prod (StableHeat.intensity a)) := by
  have hb : ∀ _ : ℝ, |(1:ℝ)| ≤ 1 := fun _ => le_of_eq abs_one
  have he := missing_energy ha hd (measurable_const (a := (1:ℝ))) hb
    (reading_sample R ha hd μ T) (sample_mass R ha hd μ hT)
  exact (memLp_two_iff_integrable_sq
    ((bare_known R d μ).segment 0 T).meas.aestronglyMeasurable).mpr he.int

lemma bare_process (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) :
    ∃ I, IntegralOn R.toNoise (bare R d μ) T I := by
  have hc := cost_of_square ((bare_known R d μ).segment 0 T) (bare_square R ha hd μ hT)
  obtain ⟨I,hi⟩ := hc.process R.toNoise hT (fun _ _ hp => ite_eq_right hp)
  refine ⟨I,hi.cadlag,fun s hs => ?_⟩
  have hu := hi.fixed s hs
  rwa [segment_iterate _ le_rfl hs.2] at hu

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.bare_known
#print axioms Manuscript.Mesh.bare_square
#print axioms Manuscript.Mesh.bare_process

