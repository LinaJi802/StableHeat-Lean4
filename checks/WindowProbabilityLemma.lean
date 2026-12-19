import checks.GlobalResponseError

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

def missesWindow (μ : SPDE.State) (u : SPDE.Density Ω) (J : ℝ → Ω → ℝ)
    (Z : ℕ → ℝ → Ω → ℝ) (T ε : ℝ) (k : ℕ) :=
  {w | ∃ t ∈ Icc (0:ℝ) T, ε ≤ |SPDE.mass μ + J t w - rhsAt μ u (window k) (Z k) t w|}

theorem LimitField.uniform_in_probability (h : LimitField N μ T u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hj : IntegralOn N (tested a (fun _ => 1) u) T J)
    (hi : ∀ k, IntegralOn N (tested a (window k) u) T (Z k)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun k => P.real (missesWindow μ u J Z T ε k)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := SPDE.cutoff_bound
  have ht := ((allowance_limit μ C (T * SPDE.mass μ)).add
    (h.stochastic_limit ha hT hj hi)).div_const ε
  rw [add_zero,zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) (fun k => ?_)
  have hw := window_expectation h ha hT hj (hi k) hC
  let B := fun w => allowance μ C (∫ z, Joint.panel u w z ∂strip T) k + peak (J-Z k) T w
  have hu : P.real (missesWindow μ u J Z T ε k) ≤ P.real {w | ε ≤ B w} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [uniform_response_control h hj hi hb] with w hn hw
    obtain ⟨t,hr,hv⟩ := hw
    exact hv.trans (hn k t hr)
  exact hu.trans ((le_div_iff₀' he).mpr
    ((mul_meas_ge_le_integral_of_nonneg hw.nn hw.int ε).trans hw.le))

theorem FullField.uniform_in_probability (h : FullField N μ u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hj : ∀ n : ℕ, IntegralOn N (tested a (fun _ => 1) u) n J)
    (hz : ∀ k n : ℕ, IntegralOn N (tested a (window k) u) n (Z k))
    (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun k => P.real (missesWindow μ u J Z T ε k)) atTop (𝓝 0) := by
  have ht := (h ⌈T⌉₊).uniform_in_probability ha (Nat.cast_nonneg _) (hj _)
    (fun _ => hz _ _) he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) (fun _ => measureReal_mono ?_)
  rintro w ⟨t,hr,hv⟩
  exact ⟨t,⟨hr.1,hr.2.trans (Nat.le_ceil T)⟩,hv⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitField.uniform_in_probability
#print axioms Manuscript.Mesh.FullField.uniform_in_probability

