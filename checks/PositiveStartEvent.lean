import checks.ClockBarrierLemma
import checks.FutureWitnessBox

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

lemma start_mem (hi : IntegralOn R.toNoise (bare R d μ) 3 I) :
    MeasurableSet[ℱ 1] {w | 0 < I 1 w} :=
  measurableSet_lt measurable_const (hi.adapted _ (by constructor <;> norm_num))

lemma start_positive (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I) :
    0 < P.real {w | 0 < I 1 w} := by
  have ht : (1:ℝ) ∈ Icc 0 3 := by constructor <;> norm_num
  have he := (bare_fixed ha hd hi ht).centered
  have hz := he.2 univ MeasurableSet.univ
  rw [setIntegral_univ] at hz
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hn
  have hh : I 1 ≤ᵐ[P] 0 := by
    have hh' : ∀ᵐ w ∂P, ¬ 0 < I 1 w := ae_iff.mpr (by simpa only [not_not] using hn)
    exact hh'.mono fun _ h => le_of_not_gt h
  have h0 := (integral_eq_iff_of_ae_le he.1 (integrable_const 0) hh).mp
    (by simpa only [integral_zero] using hz)
  have heq := (bare_variance ha hd hi ht).2
  have hy : (fun w => I 1 w ^ 2) =ᵐ[P] fun _ => 0 :=
    h0.mono fun w hw => by simp only [hw, zero_pow (by norm_num : 2 ≠ 0)]
  rw [integral_congr_ae hy,integral_zero] at heq
  exact (mul_pos (mul_pos (Cut.err_pos ha hd) zero_lt_one) (Mix.mass_pos hμ)).ne heq

lemma unmoved (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hμ : μ ≠ 0)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hb : ∀ t ∈ Icc (1:ℝ) 2, ∀ᵐ w ∂P, I 1 w ^ 2 ≤ I t w ^ 2) :
    ∀ᵐ w ∂P, 0 < I 1 w → ∀ t ∈ Icc (1:ℝ) 2, I t w = I 1 w := by
  let A := {w | 0 < I 1 w}
  have hA : MeasurableSet[ℱ 1] A := start_mem hi
  have hm := ℱ.le 1 _ hA
  apply (ae_restrict_iff' hm).mp
  apply closed_clock (D := fun w => {I 1 w}) (ae_restrict_of_ae hi.cadlag)
    (fun _ => isClosed_singleton)
  intro t ht
  have h₁ := (bare_fixed ha hd hi (show (1:ℝ) ∈ Icc 0 3 by constructor <;> norm_num)).centered.1
  have h₂ := (bare_fixed ha hd hi (show t ∈ Icc 0 3 from
    ⟨zero_le_one.trans ht.1,ht.2.trans (by norm_num)⟩)).centered.1
  have he := bare_condition ha hd hi zero_le_one ht.1 (ht.2.trans (by norm_num))
  have hl : I 1 ≤ᵐ[P.restrict A] I t :=
    (ae_restrict_iff' hm).mpr <| (no_drop ha hd hμ hi hb).mono fun _ hw hh => hw hh _ ht
  have heq : (∫ w in A, I 1 w ∂P) = ∫ w in A, I t w ∂P := by
    rw [integral_congr_ae (ae_restrict_of_ae he),setIntegral_condExp (ℱ.le 1) h₂ hA]
  exact ((integral_eq_iff_of_ae_le h₁.integrableOn h₂.integrableOn hl).mp heq).symm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.start_mem
#print axioms Manuscript.Mesh.start_positive
#print axioms Manuscript.Mesh.unmoved

