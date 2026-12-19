import checks.GlobalTests

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  [IsProbabilityMeasure P] {a T t C : ℝ} {N : Noise a P ℱ} {μ : SPDE.State}
  {u : SPDE.Density Ω} {φ : ℝ → ℝ} {F : Poisson.Field Ω}
  {I J : ℝ → Ω → ℝ} {Z : ℕ → ℝ → Ω → ℝ} {w : Ω} {i j n k : ℕ}

omit [IsProbabilityMeasure P] in
lemma diagonal_peaks {e : ℕ → ℕ → Ω → ℝ} (hn : ∀ i k w, 0 ≤ e i k w)
    (hi : ∀ i k, Integrable (e i k) P)
    (ht : ∀ i, Tendsto (fun k => ∫ w, e i k w ∂P) atTop (𝓝 0)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ᵐ w ∂P, ∀ i,
      Tendsto (fun k => e i (κ k) w) atTop (𝓝 0) := by
  obtain ⟨κ,hκ,h⟩ := extraction_forall_of_eventually
    (P := fun k l => ∀ i ∈ Iic k, (∫ w, e i l w ∂P) < (1/2:ℝ)^k)
    (fun k => (eventually_all_finite (finite_Iic k)).mpr fun i _ =>
      (ht i).eventually (gt_mem_nhds (by positivity)))
  refine ⟨κ,hκ,ae_all_iff.mpr fun i => ?_⟩
  have hq (k : ℕ) : (fun w => ‖e i (κ k) w‖) = e i (κ k) :=
    funext fun w => Real.norm_of_nonneg (hn _ _ _)
  have hs : Summable (fun k => ∫ w, ‖e i (κ k) w‖ ∂P) := by
    rw [← summable_nat_add_iff i]
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      ((summable_nat_add_iff i).mpr summable_geometric_two)
    intro k
    rw [hq]
    exact (h (k+i) i (Nat.le_add_left i k)).le
  exact (summable_sections (Y := fun k => e i (κ k)) (fun _ => hi _ _) hs).mono
    fun _ hw => hw.tendsto_atTop_zero.congr' (.of_forall fun _ =>
      Real.norm_of_nonneg (hn _ _ _))

theorem FullField.diagonal (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hj : ∀ n : ℕ, IntegralOn N (tested a (fun _ => 1) u) n J)
    (hz : ∀ i n : ℕ, IntegralOn N (tested a (window i) u) n (Z i)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ᵐ w ∂P, ∀ n : ℕ,
      Tendsto (fun k => peak (J - Z (κ k)) n w) atTop (𝓝 0) :=
  diagonal_peaks (e := fun n k => peak (J-Z k) n)
    (fun _ _ _ => peak_nonneg _ _ _)
    (fun n k => ((h n).tail_peak ha (Nat.cast_nonneg _) (hj n) (hz k n)).int)
    (fun n => (h n).stochastic_limit ha (Nat.cast_nonneg _) (hj n) (fun k => hz k n))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.diagonal_peaks
#print axioms Manuscript.Mesh.FullField.diagonal

