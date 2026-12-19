import checks.RandomSnapshots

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

def FullField (N : Noise a P ℱ) (μ : SPDE.State) (u : SPDE.Density Ω) :=
  ∀ n : ℕ, LimitField N μ n u

theorem FullField.cadlag (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, IsCadlag (fun t => restore u (max t 0) w) := by
  filter_upwards [ae_all_iff.mpr (fun n => (h n).snapshots ha (Nat.cast_nonneg n))]
    with w hw
  exact AllSnapshots.cadlag (f := pictures u w) hw

theorem FullField.adapted (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t) :
    Measurable[ℱ t] (restore u t) := by
  obtain ⟨i,hi⟩ := exists_nat_gt t
  let _ := N.complete
  refine @measurable_rays Ω (ℱ t) (restore u t) ?_
  intro q n
  obtain ⟨I,hI⟩ := (h i).weak _ (ray_smooth q n)
  have hm := response_adapted (h i).pred hI.1 μ (ray_smooth q n) ⟨ht,hi.le⟩
  have he := (h i).restore_eval ha (Nat.cast_nonneg _) (ray_smooth q n) hI
  intro A hA
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hA)
    (he.mono fun w hw => by simp only [mem_preimage,hw t ⟨ht,hi⟩])

theorem FullField.initial (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, restore u 0 w = μ := by
  have hp : 0 < ((1:ℕ):ℝ) := by norm_num
  have he (q n) : ∀ᵐ w ∂P, eval (restore u 0 w) (rayTest q n) = eval μ (rayTest q n) := by
    obtain ⟨I,hI⟩ := (h 1).weak _ (ray_smooth q n)
    filter_upwards [(h 1).restore_eval ha hp.le (ray_smooth q n) hI,
      response_zero hp.le hI.1 μ (rayTest q n) u] with w hw h'
    exact (hw 0 ⟨le_rfl,hp⟩).trans h'
  filter_upwards [ae_all_iff.mpr fun q => ae_all_iff.mpr (he q)] with w hw
  exact determine_state hw

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FullField.cadlag
#print axioms Manuscript.Mesh.FullField.adapted
#print axioms Manuscript.Mesh.FullField.initial

