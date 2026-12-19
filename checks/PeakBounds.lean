import checks.PeakIncludesPoint
import checks.CutoffMaximal
import Mathlib.Probability.Moments.Variance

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

lemma root_budget [IsProbabilityMeasure P] (hm : Measurable Y) (hn : ∀ w, 0 ≤ Y w)
    (hi : Budget P (fun w => Y w ^ 2) C) : Budget P Y √C := by
  have hp := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi.int
  have hv := variance_nonneg Y P
  rw [variance_eq_sub hp] at hv
  refine ⟨ae_of_all _ hn,hp.integrable (by norm_num),?_⟩
  exact Real.le_sqrt_of_sq_le (le_trans (sub_nonneg.mp hv) hi.le)

omit m in
lemma peak_triangle {w : Ω} (hi : IsCadlag (fun t => I (max t 0) w))
    (hj : IsCadlag (fun t => J (max t 0) w)) (hk : IsCadlag (fun t => K (max t 0) w))
    (hT : 0 ≤ T) :
    peak (I-K) T w ≤ peak (I-J) T w + peak (J-K) T w := by
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t,ht,rfl⟩
  exact (abs_sub_le (I t w) (J t w) (K t w)).trans (add_le_add
    (peak_at (I := I-J) (hi.sub hj) ht) (peak_at (I := J-K) (hj.sub hk) ht))

lemma peak_meas_sub (hi : IntegralOn N D₁ T I) (hj : IntegralOn N D₂ T J) (hT : 0 ≤ T) :
    Measurable (peak (I-J) T) := by
  let _ := N.complete
  exact (peak_meas (I := I-J) (P := P) (ℱ := ℱ)
    ((hi.cadlag.and hj.cadlag).mono fun _ h => h.1.sub h.2) hT
    (fun t ht => (hi.adapted t ht).sub (hj.adapted t ht))).mono (ℱ.le T) le_rfl

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.root_budget
#print axioms Manuscript.Mesh.peak_triangle
#print axioms Manuscript.Mesh.peak_meas_sub

