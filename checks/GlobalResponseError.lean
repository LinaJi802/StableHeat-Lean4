import checks.PeaksOnAllHorizons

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

def rhsAt (μ : SPDE.State) (u : SPDE.Density Ω) (φ : ℝ → ℝ) (I : ℝ → Ω → ℝ)
    (t : ℝ) (w : Ω) :=
  SPDE.eval μ φ + 1/2 * alongStrip (lap φ) t (Joint.panel u w) + I t w

omit m in
lemma rhsAt_eq (μ u φ I) (ht : t ≤ T) (w : Ω) :
    response T μ u φ I t w = rhsAt μ u φ I t w := by
  rw [response,rhsAt,min_eq_left ht]

lemma allowance_budget (h : LimitField N μ T u) (hC : 0 ≤ C) (k) :
    Budget P (fun w => allowance μ C (∫ z, Joint.panel u w z ∂strip T) k)
      (allowance μ C (T * SPDE.mass μ) k) := by
  have hc := Budget.constant P (abs_nonneg (SPDE.mass μ - SPDE.eval μ (window k)))
  rw [probReal_univ,one_mul] at hc
  exact hc.add ((h.mass.scale (show 0 ≤ C/(radius k)^2 by positivity)).scale (by norm_num))

lemma window_expectation (h : LimitField N μ T u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hj : IntegralOn N (tested a (fun _ => 1) u) T J)
    (hi : IntegralOn N (tested a (window k) u) T I) (hC : 0 ≤ C) :
    Budget P (fun w => allowance μ C (∫ z, Joint.panel u w z ∂strip T) k + peak (J-I) T w)
      (allowance μ C (T * SPDE.mass μ) k + ∫ w, peak (J-I) T w ∂P) := by
  have ht := h.tail_peak ha hT hj hi
  exact (allowance_budget h hC k).add ⟨ht.nn,ht.int,le_rfl⟩

omit [IsProbabilityMeasure P] in
lemma uniform_response_control (h : LimitField N μ T u) (hj : IntegralOn N
    (tested a (fun _ => 1) u) T J) (hi : ∀ k, IntegralOn N (tested a (window k) u) T (Z k))
    (hb : ∀ R > (0:ℝ), ∀ x, |lap (SPDE.cutoff R) x| ≤ C / R^2) :
    ∀ᵐ w ∂P, ∀ k, ∀ t ∈ Icc (0:ℝ) T, |SPDE.mass μ + J t w -
      rhsAt μ u (window k) (Z k) t w| ≤
      allowance μ C (∫ z, Joint.panel u w z ∂strip T) k + peak (J-Z k) T w := by
  filter_upwards [h.finite,hj.cadlag,ae_all_iff.mpr (fun k => (hi k).cadlag)] with w hw hc hk k t ht
  rw [← rhsAt_eq μ u _ _ ht.2]
  exact response_error ht hw (fun _ => h.nonneg _ _ _) hb (hk k) hc μ k

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.rhsAt_eq
#print axioms Manuscript.Mesh.allowance_budget
#print axioms Manuscript.Mesh.window_expectation
#print axioms Manuscript.Mesh.uniform_response_control

