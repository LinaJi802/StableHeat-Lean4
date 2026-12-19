import checks.EssentialCadlag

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

def pictures (u : SPDE.Density Ω) (w : Ω) (t : ℝ) := snapshot (u t w)
def restore (u : SPDE.Density Ω) (t : ℝ) (w : Ω) := approach (pictures u w) t

lemma LimitField.read (hu : LimitField N μ T u) (hT : 0 ≤ T)
    (hφ : SPDE.Test φ) (hi : fieldEquation N μ T u φ I) :
    ∀ᵐ w ∂P, IsCadlag (fun t => response T μ u φ I (max t 0) w) ∧
      (fun t => eval (pictures u w t) φ) =ᵐ[spanTime T] fun t =>
        response T μ u φ I (max t 0) w := by
  filter_upwards [hu.finite,hi.1.cadlag,hu.slices,response_ae hu hφ hi] with w hf hc hd he
  refine ⟨response_cadlag hf hT μ hφ hc,?_⟩
  filter_upwards [hd,he,ae_restrict_mem measurableSet_Ioc] with t ht hr hs
  rw [max_eq_left hs.1.le]
  exact ((snapshot_rep ht).eval _).trans hr

variable [IsProbabilityMeasure P]

theorem LimitField.snapshots (hu : LimitField N μ T u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, Snapshots (pictures u w) T := by
  choose I hi using fun q n => hu.weak _ (ray_smooth q n)
  filter_upwards [hu.tight ha hT,ae_all_iff.mpr fun q => ae_all_iff.mpr fun n =>
    hu.read hT (ray_smooth q n) (hi q n)] with w hw hh
  exact ⟨hw,fun q n => ⟨_,hh q n⟩⟩

theorem LimitField.restore_eval (hu : LimitField N μ T u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hφ : SPDE.Test φ) (hi : fieldEquation N μ T u φ I) :
    ∀ᵐ w ∂P, ∀ t ∈ Ico (0:ℝ) T, eval (restore u t w) φ = response T μ u φ I t w := by
  filter_upwards [hu.snapshots ha hT,hu.read hT hφ hi] with w hw hh t ht
  simpa only [restore,max_eq_left ht.1] using hw.test hφ hh.2 hh.1 ht

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitField.read
#print axioms Manuscript.Mesh.LimitField.snapshots
#print axioms Manuscript.Mesh.LimitField.restore_eval

