import checks.WindowProbabilityLemma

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

def windowControl (μ : SPDE.State) (u : SPDE.Density Ω) (J : ℝ → Ω → ℝ)
    (Z : ℕ → ℝ → Ω → ℝ) (κ : ℕ → ℕ) (w : Ω) (T : ℝ) :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k, ∀ t ∈ Icc (0:ℝ) T,
    |SPDE.mass μ + J t w - rhsAt μ u (window (κ k)) (Z (κ k)) t w| ≤ e k

theorem FullField.all_window_control (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hj : ∀ n : ℕ, IntegralOn N (tested a (fun _ => 1) u) n J)
    (hz : ∀ k n : ℕ, IntegralOn N (tested a (window k) u) n (Z k)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ᵐ w ∂P, ∀ T : ℝ, windowControl μ u J Z κ w T := by
  obtain ⟨C,_,hb⟩ := SPDE.cutoff_bound
  obtain ⟨κ,hκ,hh⟩ := h.diagonal ha hj hz
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hh,ae_all_iff.mpr (fun n => uniform_response_control (h n) (hj n)
    (fun k => hz k n) hb)] with w hw hu T
  let i := ⌈T⌉₊
  let b := ∫ z, Joint.panel u w z ∂strip i
  have hl := ((allowance_limit μ C b).comp hκ.tendsto_atTop).add (hw i)
  rw [add_zero] at hl
  exact ⟨_,hl,fun k t ht => hu i (κ k) t ⟨ht.1,ht.2.trans (Nat.le_ceil _)⟩⟩

omit m in
theorem windowControl.uniform {κ : ℕ → ℕ} (h : windowControl μ u J Z κ w T) :
    TendstoUniformlyOn (fun k t => rhsAt μ u (window (κ k)) (Z (κ k)) t w)
      (fun t => SPDE.mass μ + J t w) atTop (Icc (0:ℝ) T) := by
  obtain ⟨e,he,hb⟩ := h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with k hk t ht
  rw [Real.dist_eq]
  exact (hb k t ht).trans_lt hk

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FullField.all_window_control
#print axioms Manuscript.Mesh.windowControl.uniform

