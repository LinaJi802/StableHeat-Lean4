import StableHeat.Levy.Normalization
import StableHeat.Calculus
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Poisson random measures and deterministic compensated integrals

We use the conditional Laplace functional definition of a Poisson random
measure. It specifies the joint distribution of counts on disjoint sets by
taking linear combinations of their indicators. Conditioning is expressed
by integrating over events in the past. No identity for a random integrand
is included in the definition.
-/
noncomputable section
namespace StableHeat
open MeasureTheory Real Set Filter Topology
open scoped ENNReal

abbrev Mark := ℝ × ℝ × ℝ

def intensity (a : ℝ) : Measure Mark :=
  (volume.restrict (Ioi (0:ℝ))).prod (volume.prod (nu a))

instance (a : ℝ) : SigmaFinite (intensity a) := by unfold intensity; infer_instance

namespace Poisson
variable {a s t r : ℝ} {f : Mark → ℝ}

def κ (v : ℝ) := exp (-v) - 1 + v
@[simp] lemma κ_zero : κ 0 = 0 := by simp [κ]
lemma κ_nn (v : ℝ) : 0 ≤ κ v := by unfold κ; linarith only [add_one_le_exp (-v)]
lemma κ_dbl {v : ℝ} (hv : 0 ≤ v) : κ (2*v) ≤ 4*κ v := by
  have h : 0 ≤ 4*κ v-κ (2*v) := by
    apply le_trans (show (0:ℝ) ≤ 4*κ 0-κ (2*0) by simp)
    refine inc_of_hasDeriv (f := fun x => 4*κ x-κ (2*x)) hv
      (by unfold κ; fun_prop) ?_
    intro x _
    have h (c : ℝ) : HasDerivAt (fun y => κ (c*y)) (c*(1-exp (-(c*x)))) x := by
      apply (((((hasDerivAt_id' x).const_mul c).neg.exp).sub_const 1).add
        ((hasDerivAt_id' x).const_mul c)).congr_deriv
      simp only [Pi.neg_apply]
      ring
    have h₁ : HasDerivAt κ (1-exp (-x)) x := by simpa using h 1
    refine ⟨_,(h₁.const_mul 4).sub (h 2),?_⟩
    rw [show -(2*x) = -x + -x by ring,exp_add]
    nlinarith [sq_nonneg (1-exp (-x))]
  linarith

def action (m : Measure Mark) (f : Mark → ℝ) := ∫ p, κ |f p| ∂m

lemma action_nn (m : Measure Mark) (f : Mark → ℝ) : 0 ≤ action m f :=
  integral_nonneg fun _ => κ_nn _

/-- Bounded deterministic test on a set of finite intensity. -/
structure Slab (a s t : ℝ) (f : Mark → ℝ) : Prop where
  meas : Measurable f
  size : ∃ C : ℝ, ∀ p, |f p| ≤ C
  time : ∀ p, p.1 ∉ Ioc s t → f p = 0
  finite : intensity a (Function.support f) < ∞

namespace Slab

lemma integrable (h : Slab a s t f) : Integrable f (intensity a) := by
  obtain ⟨C,hC⟩ := h.size
  have e := IntegrableOn.of_bound h.finite h.meas.aestronglyMeasurable C
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC p)
  have hm : MeasurableSet (Function.support f) := h.meas (measurableSet_singleton 0).compl
  simpa using e.integrable_indicator hm

lemma comp (h : Slab a s t f) {g : ℝ → ℝ} (hg : Continuous g) (hz : g 0 = 0) :
    Slab a s t (fun p => g (f p)) := by
  obtain ⟨C,hC⟩ := h.size
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-C) C) hg.continuousOn
  refine ⟨hg.measurable.comp h.meas,⟨B,fun p => ?_⟩,fun p hp => ?_,?_⟩
  · simpa only [Real.norm_eq_abs] using hB (f p) (abs_le.mp (hC p))
  · rw [h.time p hp,hz]
  · apply lt_of_le_of_lt _ h.finite
    exact measure_mono (fun p hp he => hp (show g (f p) = 0 by rw [he,hz]))

lemma mul (h : Slab a s t f) (c : ℝ) : Slab a s t (fun p => c*f p) :=
  h.comp (continuous_const.mul continuous_id') (mul_zero c)

lemma cost (h : Slab a s t f) : Integrable (fun p => κ |f p|) (intensity a) :=
  (h.comp (g := fun x => κ |x|) (by unfold κ; fun_prop) (by simp)).integrable

end Slab

variable {Ω : Type*} [m : MeasurableSpace Ω]

def raw (N : Ω → Measure Mark) (f : Mark → ℝ) (ω : Ω) := ∫ p, f p ∂N ω

def compensated (a : ℝ) (N : Ω → Measure Mark) (f : Mark → ℝ) (ω : Ω) :=
  raw N f ω - ∫ p, f p ∂intensity a

/-- Usual conditions on the filtration and conditional Poisson law.
The intensity and transform are imposed only on deterministic tests. -/
structure Noise (a : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ m) where
  N : Ω → Measure Mark
  usual : ℱ.IsRightContinuous
  complete : ℱ.IsComplete P
  support : ∀ᵐ ω ∂P, ∀ᵐ p ∂N ω, 0 < p.1 ∧ 0 < p.2.2
  adapted : ∀ {s t f}, 0 ≤ s → s ≤ t → Slab a s t f → Measurable[ℱ t] (raw N f)
  finite : ∀ {s t f}, 0 ≤ s → s ≤ t → Slab a s t f → ∀ᵐ ω ∂P, Integrable f (N ω)
  mean : ∀ {s t f}, 0 ≤ s → s ≤ t → Slab a s t f → ∀ A, MeasurableSet[ℱ s] A →
    (∫ ω in A, raw N f ω ∂P) = P.real A * ∫ p, f p ∂intensity a
  law : ∀ {s t f}, 0 ≤ s → s ≤ t → Slab a s t f → ∀ A, MeasurableSet[ℱ s] A →
    (∫ ω in A, exp (-raw N f ω) ∂P) =
      P.real A * exp (∫ p, exp (-f p)-1 ∂intensity a)

end Poisson
end StableHeat
