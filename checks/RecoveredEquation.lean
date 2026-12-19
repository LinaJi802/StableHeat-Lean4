import checks.RecoveredDensity
import StableHeat.Paper.Equation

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
variable {ν : SPDE.State}
variable [IsProbabilityMeasure P]

theorem FullField.process (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    Paper.Process P ℱ μ (restore u) u :=
  ⟨fun _ ht => h.adapted ha ht,h.cadlag ha,h.initial ha,(h 0).nonneg,(h 0).pred,
    h.distribution ha⟩

lemma FullField.drift (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) (hφ : SPDE.Test φ)
    (ht : t ≤ n) : ∀ᵐ w ∂P, SPDE.drift (restore u) φ w 0 t =
      1/2 * alongStrip (lap φ) t (Joint.panel u w) := by
  obtain ⟨_,_,hb⟩ := hφ.lap_bound
  filter_upwards [h.common ha,(h n).finite] with w hw hf
  rw [SPDE.drift,alongStrip_eq hf hφ.lap_continuous.measurable hb ht]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono_set volume
    (show Ioc (0:ℝ) t ⊆ Ioi 0 from fun _ ht => ht.1)) hw] with r hr
  exact hr.eval _

lemma FullField.increment (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) (hφ : SPDE.Test φ)
    (ht : 0 ≤ t) :
    LocalIntegral N 0 t (segmentField (tested a φ u) 0 t)
      (Joint.output (restore u) φ 0 t) := by
  obtain ⟨i,hi⟩ := exists_nat_gt t
  obtain ⟨I,hI⟩ := (h i).weak _ hφ
  refine (hI.1.fixed t ⟨ht,hi.le⟩).toLocal.congr ?_
  filter_upwards [(h i).restore_eval ha (Nat.cast_nonneg _) hφ hI,h.initial ha,
    h.drift ha hφ hi.le] with w hw h₁ h₂
  rw [Joint.output,hw _ ⟨ht,hi⟩,response,min_eq_left hi.le,h₁,h₂]
  ring

theorem FullField.weak (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    Paper.WeakSolution N μ (restore u) u := by
  refine ⟨h.process ha,fun φ hφ => ⟨Joint.output (restore u) φ 0,⟨?_,?_⟩,?_⟩⟩
  · exact (h.cadlag ha).mono fun _ hw => Paper.output_cadlag hw hφ
  · exact fun t ht => (h.increment ha hφ ht).prob ht
  filter_upwards [h.initial ha] with w hw t _
  rw [Joint.output,SPDE.drift,SPDE.lap,hw]
  ring

theorem FullField.solution (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    SPDE.Solution N μ (restore u) u :=
  (h.weak ha).solution ha

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FullField.process
#print axioms Manuscript.Mesh.FullField.drift
#print axioms Manuscript.Mesh.FullField.increment
#print axioms Manuscript.Mesh.FullField.weak
#print axioms Manuscript.Mesh.FullField.solution

