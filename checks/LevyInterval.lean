import checks.JumpRatioChange

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}
open SPDE.Dynkin

lemma levy_interval (ha : a ∈ Ioo (1:ℝ) 2) (f : ℝ → ℝ) :
    (∫ z in Ioc (1:ℝ) 2, f z ∂nu a) =
    cAlpha a * ∫ z in Ioc (1:ℝ) 2, z^(-1-a)*f z := by
  rw [← integral_indicator measurableSet_Ioc,Levy.integral_nu ha,
    ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioc]
  apply congrArg (cAlpha a * ·)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ Ioc (1:ℝ) 2
  · simp only [indicator_of_mem (show z ∈ Ioi (0:ℝ) from zero_lt_one.trans hz.1),
      indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

lemma levy_interval_bound (ha : a ∈ Ioo (1:ℝ) 2) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    cAlpha a * 2^(-1-a) * (∫ z in (1:ℝ)..2, f z) ≤ ∫ z in Ioc (1:ℝ) 2, f z ∂nu a := by
  have hu : ContinuousOn (fun z : ℝ => z^(-1-a)*f z) (Icc (1:ℝ) 2) :=
    ((show ContinuousOn (fun z : ℝ => z) (Icc (1:ℝ) 2) from continuousOn_id).rpow_const fun _ hz => Or.inl (zero_lt_one.trans_le hz.1).ne').mul
      hf.continuousOn
  rw [levy_interval ha,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),mul_assoc,
    ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (hf.integrableOn_Ioc.const_mul _) (hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc (fun z hz => ?_)) (Levy.c_pos ha).le
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos (zero_lt_one.trans hz.1) hz.2 (by linarith [ha.1])) (hn z)

theorem restricted_separation (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hl : ε ≤ 1) :
    ∃ c > 0, ∀ t s, 0 ≤ t → 0 ≤ s → t+s = 1 → ε ≤ |t-s| →
      ∀ x ≥ 0, ∀ y ≥ 0, IntegrableOn (contrast a t s 1 x y) (Ioc 1 2) (nu a) ∧
      c ≤ ∫ r in Ioc (1:ℝ) 2,
        (exp (-r*t^(1/a)/2)*√(1+x*r)-exp (-r*s^(1/a)/2)*√(1+y*r))^2 ∂nu a := by
  obtain ⟨C,hC,h⟩ := uniform (zero_lt_one.trans ha.1) he hl
  have hp := Levy.c_pos ha
  have hc : 0 < cAlpha a * 2^(-1-a) * C := by positivity
  refine ⟨_,hc,fun t s ht hs hts hd x hx y hy => ?_⟩
  have hu : cAlpha a * 2^(-1-a) * C ≤
      ∫ r in Ioc 1 2, contrast a t s 1 x y r ∂nu a :=
    (mul_le_mul_of_nonneg_left (h t s ht hs hts hd x hx y hy) (by positivity)).trans
      (levy_interval_bound ha (by unfold contrast wave; fun_prop) (fun _ => sq_nonneg _))
  refine ⟨?_,hu⟩
  by_contra hi
  rw [integral_undef hi] at hu
  exact hc.not_ge hu

end Details

end Manuscript

#print axioms Manuscript.Details.levy_interval
#print axioms Manuscript.Details.levy_interval_bound
#print axioms Manuscript.Details.restricted_separation

