import StableHeat.Heat.Borel
import StableHeat.SPDE.LogLaplace
import Mathlib.Probability.ConditionalExpectation

/-! The log-Laplace identity for bounded nonnegative Borel functions. -/
noncomputable section
namespace StableHeat
open Real Set MeasureTheory Filter Topology Heat Poisson
variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a s t B : ℝ}

lemma Heat.Data.limit (ha : a ∈ Ioo (1:ℝ) 2) (hf : ∀ n, Data (f n)) (hg : Data g)
    (hb : ∀ n x, |f n x| ≤ B)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (t x) :
    Tendsto (fun n => functionV a (f n) t x) atTop (𝓝 (functionV a g t x)) := by
  obtain ⟨C,hc⟩ := hg.bound
  have he : Tendsto (fun n => P t (fun y => |f n y - g y|) x) atTop
      (𝓝 (P t (fun _ => 0) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B+C)
      (fun n => (((hf n).toBB.sub hg.toBB).norm.integral t x).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hb _ _) (hc _))
    · simpa only [sub_self,abs_zero] using ((h (x+√t*y)).sub_const (g (x+√t*y))).abs
  rw [P_const] at he
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds he (fun _ => dist_nonneg)
    fun n => by rw [Real.dist_eq]; exact (hf n).distance hg ha _ _)

namespace SPDE
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {μ : State} {u : Density Ω}

lemma Segment.transform_limit (h : Segment N μ X u t) (ht : 0 ≤ t) (A : Set Ω)
    (hf : ∀ n, Data (f n)) (hb : ∀ n x, |f n x| ≤ B)
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ ω in A, transform (f n) (X t ω) ∂P) atTop
      (𝓝 (∫ ω in A, transform g (X t ω) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (h.transform_integrable ht (hf n).meas (hf n).nn).integrableOn.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun _ => transform_bound (hf n).nn _)
    (ae_of_all _ fun ω => Real.continuous_exp.continuousAt.tendsto.comp
      (eval_limit (X t ω) (fun n => (hf n).meas) hb hl).neg)

theorem Segment.laplace_set (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data g) (hs : 0 ≤ s) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, transform g (X t ω) ∂P) =
      ∫ ω in A, transform (functionV a g (t-s)) (X s ω) ∂P := by
  refine Data.induction (R := fun f => (∫ ω in A, transform f (X t ω) ∂P) =
    ∫ ω in A, transform (functionV a f (t-s)) (X s ω) ∂P) ?_ ?_ hg
  · exact fun _ hf hc => h.laplace_continuous ha hf hc hs hst hA
  · intro f g B hf hg hb hl ih
    have h₁ := h.transform_limit (hs.trans hst) A hf hb hl
    have h₂ := (h.shrink hst).transform_limit hs A (fun n => (hf n).sol ha (t-s))
      (fun n => (hf n).estimate ha (hb n) (t-s)) (Data.limit ha hf hg hb hl (t-s))
    exact tendsto_nhds_unique (h₁.congr' (.of_forall ih)) h₂

theorem Solution.laplace_set (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data g) (hs : 0 ≤ s) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, transform g (X t ω) ∂P) =
      ∫ ω in A, transform (functionV a g (t-s)) (X s ω) ∂P :=
  (h.segment t).laplace_set ha hg hs hst hA

theorem Solution.conditional_laplace (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data g) (hs : 0 ≤ s) (hst : s ≤ t) :
    P[(fun ω => transform g (X t ω)) | ℱ s] =ᵐ[P]
      (fun ω => transform (functionV a g (t-s)) (X s ω)) := by
  have hd := hg.sol ha (t-s)
  have hm := (transform_meas hd.meas hd.nn).comp (h.adapted s hs)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (h.transform_integrable (hs.trans hst) hg.meas hg.nn)
    (fun _ _ _ => (h.transform_integrable hs hd.meas hd.nn).integrableOn)
    (fun _ hA _ => (h.laplace_set ha hg hs hst hA).symm) hm.aestronglyMeasurable).symm

end SPDE
end StableHeat
