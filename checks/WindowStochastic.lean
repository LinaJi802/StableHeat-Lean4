import checks.TailPower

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

theorem LimitField.total_process (hu : LimitField N μ T u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    ∃ J, IntegralOn N (tested a (fun _ => 1) u) T J :=
  (two_processes N ha hT measurable_const (fun _ => (abs_one : |(1:ℝ)| = 1).le)
    hu.reader (hu.mass.transfer hu.reader.mass.symm)).1

theorem LimitField.stochastic_limit (hu : LimitField N μ T u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hj : IntegralOn N (tested a (fun _ => 1) u) T J)
    (hi : ∀ n, IntegralOn N (tested a (window n) u) T (Z₀ n)) :
    Tendsto (fun n => ∫ w, peak (J-Z₀ n) T w ∂P) atTop (𝓝 0) := by
  have h₀ := zero_lt_one.trans ha.1
  have he := (hu.outer_limit.rpow_const_nhds_zero (by positivity : 0 < 1/a)).const_mul
    (weakFactor a * 1)
  rw [mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => integral_nonneg (peak_nonneg _ _))
    (fun n => (hu.tail_peak ha hT hj (hi n)).le)

omit [IsProbabilityMeasure P] in
lemma summable_peaks {e : ℕ → Ω → ℝ} (hn : ∀ i w, 0 ≤ e i w)
    (hi : ∀ n, Integrable (e n) P)
    (ht : Tendsto (fun n => ∫ w, e n w ∂P) atTop (𝓝 0)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ᵐ w ∂P, Tendsto (fun n => e (κ n) w) atTop (𝓝 0) := by
  obtain ⟨κ,hκ,h⟩ := extraction_forall_of_eventually
    (P := fun n l => (∫ w, e l w ∂P) < (1/2:ℝ)^n)
    (fun n => ht.eventually (gt_mem_nhds (by positivity)))
  have hh (n : ℕ) : (fun w => ‖e (κ n) w‖) = e (κ n) :=
    funext fun w => Real.norm_of_nonneg (hn _ _)
  have hs := summable_sections (Y := fun n w => e (κ n) w) (fun n => hi _)
    (.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => by rw [hh n]; exact (h n).le) summable_geometric_two)
  refine ⟨κ,hκ,hs.mono fun w hw => ?_⟩
  exact hw.tendsto_atTop_zero.congr' (Eventually.of_forall fun _ => Real.norm_of_nonneg (hn _ _))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitField.total_process
#print axioms Manuscript.Mesh.LimitField.stochastic_limit
#print axioms Manuscript.Mesh.summable_peaks

