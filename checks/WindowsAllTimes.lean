import checks.CommonCutoffReadings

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

/-- One choice of integral processes and one deterministic subsequence
on the whole half-line. The error envelope is independent of t. -/
theorem FullField.windows_everywhere (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ (κ : ℕ → ℕ) (J : ℝ → Ω → ℝ) (Z : ℕ → ℝ → Ω → ℝ),
    StrictMono κ ∧ Paper.IntegralProcess N u (fun _ => 1) J ∧
    (∀ k, Paper.IntegralProcess N u (window k) (Z k)) ∧
    (∀ T : ℝ, ∀ ε > 0, Tendsto (fun k => P.real (missesWindow μ u J Z T ε k))
      atTop (𝓝 0)) ∧
    ∀ᵐ w ∂P, (∀ᵐ t ∂volume, 0 < t → readsWindow μ u J Z w t) ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun k t => rhsAt μ u (window (κ k)) (Z (κ k)) t w)
        (fun t => SPDE.mass μ + J t w) atTop (Icc (0:ℝ) T) ∧
      ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t ∈ Icc (0:ℝ) T,
        readsWindow μ u J Z w t → ∀ k,
          let b := SPDE.mass μ + J t w - rhsAt μ u (window (κ k)) (Z (κ k)) t w
          (∫ x in (support (window (κ k)))ᶜ, u t w x) ≤ b ∧
          ((snapshot (u t w)) : Measure ℝ).real (tsupport (window (κ k)))ᶜ ≤ b ∧ b ≤ e k := by
  obtain ⟨J,hp,hj⟩ := h.total_test ha
  choose Z hz hi using fun k => h.test_process (window_test k)
  have hm (n : ℕ) := hj (n:ℝ)
  have hu (k n : ℕ) := (hi k n).1
  obtain ⟨κ,hκ,hw⟩ := h.all_window_control ha hm hu
  refine ⟨κ,J,Z,hκ,hp,hz,fun T _ he => h.uniform_in_probability ha hm hu T he,?_⟩
  filter_upwards [hw,h.reads_windows hi hκ hw] with w hc hr
  refine ⟨hr,fun T => ⟨(hc T).uniform,?_⟩⟩
  obtain ⟨e,he,hb⟩ := hc T
  refine ⟨e,he,fun t ht hq k => ?_⟩
  exact ⟨(hq.tails _).1,(hq.tails _).2,(le_abs_self _).trans (hb k t ht)⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FullField.windows_everywhere

