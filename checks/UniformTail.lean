import checks.OutsideSupport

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
variable [IsProbabilityMeasure P] {Z₀ : ℕ → ℝ → Ω → ℝ}

theorem LimitField.uniform_tail (hu : LimitField N μ T u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) :
    ∃ (κ : ℕ → ℕ) (J : ℝ → Ω → ℝ) (Z₀ : ℕ → ℝ → Ω → ℝ),
      StrictMono κ ∧ IntegralOn N (tested a (fun _ => 1) u) T J ∧
      (∀ j, fieldEquation N μ T u (window j) (Z₀ j)) ∧
      ∀ᵐ w ∂P, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        (∀ n, ∀ t ∈ Icc (0:ℝ) T, |SPDE.mass μ + J t w -
          response T μ u (window (κ n)) (Z₀ (κ n)) t w| ≤ e n) ∧
        ∀ᵐ t ∂spanTime T, SPDE.Slice (u t w) ∧ SPDE.total (u t w) = SPDE.mass μ + J t w ∧
          ∀ n, let b := SPDE.mass μ + J t w - response T μ u (window (κ n)) (Z₀ (κ n)) t w
               (∫ x in (support (window (κ n)))ᶜ, u t w x) ≤ b ∧
               ((snapshot (u t w)) : Measure ℝ).real (tsupport (window (κ n)))ᶜ ≤ b ∧ b ≤ e n := by
  obtain ⟨J,hj⟩ := hu.total_process ha hT
  choose Z₀ hz using fun n => hu.weak _ (window_test n)
  obtain ⟨κ,hκ,hh⟩ := hu.uniform_windows ha hT hj (fun n => (hz n).1)
  refine ⟨κ,J,Z₀,hκ,hj,hz,?_⟩
  filter_upwards [hh,hu.slices,hu.common_response hz] with w he hw hq
  obtain ⟨e,he,hb⟩ := he
  refine ⟨e,he,hb,?_⟩
  filter_upwards [hw,hq,ae_restrict_mem measurableSet_Ioc] with t ht hd hr
  have hd' (n) := hb n t (Ioc_subset_Icc_self hr)
  have hf : SPDE.total (u t w) = SPDE.mass μ + J t w :=
    total_on_slice ht hκ he fun n => by rw [hd]; exact hd' n
  refine ⟨ht,hf,fun n => ⟨?_,?_,(le_abs_self _).trans (hd' n)⟩⟩
  · simpa only [hf,hd] using outside_support ht (κ n)
  · simpa only [hf,hd] using outside_closed ht (κ n)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitField.uniform_tail

