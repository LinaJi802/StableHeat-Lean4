import checks.LeftMass

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} {X Y : SPDE.Path Ω} {r s T : ℝ} {n : ℕ} {w : Ω}
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : ℝ} {μ η : State} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω}

lemma cost_integrable (hx : SPDE.Solution N μ X u) {σ : Ω → ℝ} (hσ : Cutoff ℱ T σ) :
    Integrable (massCost X σ) P := by
  have hm : Measurable σ := Joint.stop_meas hσ.stop
  have hi : Integrable (fun z : Ω × ℝ => mass (X z.2 z.1))
      (P.prod (volume.restrict (Ioc 0 T))) :=
    (hx.total_integrable (s := 0) le_rfl T).congr
      ((hx.slices (s := 0) le_rfl T).mono fun _ h => h.total)
  let S := {z : Ω × ℝ | z.2 ≤ σ z.1}
  have hs : MeasurableSet S := measurableSet_le measurable_snd (hm.comp measurable_fst)
  refine (hi.indicator hs).integral_prod_left.congr (ae_of_all _ fun w => ?_)
  have he : (fun t => S.indicator (fun z : Ω × ℝ => mass (X z.2 z.1)) (w,t)) =
      (Iic (σ w)).indicator (fun r => mass (X r w)) := by
    ext t
    simp only [S,indicator,mem_ofPred_eq,mem_Iic]
  have hh : Iic (σ w) ∩ Ioc 0 T = Ioc 0 (σ w) := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans (hσ.range w).2⟩⟩
  dsimp only
  rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,hh]
  rfl

omit [IsProbabilityMeasure P] in
theorem ae_prior_bound (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v) :
    ∀ᵐ w ∂P, ∀ n : ℕ, ∀ T s : ℝ, s ∈ Ioc 0 (capTime X Y T n w) →
      ∀ Q, Q = X ∨ Q = Y → mass (Paper.prior Q w s) ≤ (n:ℝ) := by
  filter_upwards [hx.cadlag,hy.cadlag] with w h k n T s hs Q hq
  exact either_prior h k hs hq

theorem stopped_cost (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) T) (n : ℕ)
    {Q : SPDE.Path Ω} (hq : Q = X ∨ Q = Y) :
    let σ := capTime X Y (T-ε) n
    Integrable (massCost Q σ) P ∧
    (∫ w, (∫ r in Ioc 0 (σ w), mass (Q r w)) ∂P) ≤ (n:ℝ)*(∫ w, σ w ∂P) ∧
    (n:ℝ)*(∫ w, σ w ∂P) ≤ (n:ℝ)*T := by
  intro σ
  have hT := sub_nonneg.mpr he.2.le
  have hs := cap_stopping hx hy hT n
  have hi : Integrable (massCost Q σ) P := by
    rcases hq with rfl|rfl
    · exact cost_integrable hx hs
    exact cost_integrable hy hs
  have hm : Integrable σ P := (integrable_const T).mono'
    (Joint.stop_meas hs.stop).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hs.range w).1]
      exact (hs.range w).2.trans (sub_le_self _ he.1.le))
  refine ⟨hi,?_,mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)⟩
  · rw [← integral_const_mul]
    apply integral_mono_ae hi (hm.const_mul _)
    filter_upwards [hx.cadlag,hy.cadlag] with w h k
    exact cost_cap h k hT n hq
  simpa using integral_mono hm (integrable_const T)
    (fun w => (hs.range w).2.trans (sub_le_self _ he.1.le))

end Details

end Manuscript

#print axioms Manuscript.Details.cost_integrable
#print axioms Manuscript.Details.ae_prior_bound
#print axioms Manuscript.Details.stopped_cost

