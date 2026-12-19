import checks.AnalyticMinimum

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

theorem normalized_levy (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hl : ε ≤ 1) :
    ∃ c > 0, ∀ t s, 0 ≤ t → 0 ≤ s → t+s = 1 → ε ≤ |t-s| →
      ∀ x ≥ 0, ∀ y ≥ 0, IntegrableOn (contrast a t s 1 x y) (Ioc 1 2) (nu a) ∧
        c*(1+x+y) ≤ ∫ r in Ioc (1:ℝ) 2, contrast a t s 1 x y r ∂nu a := by
  obtain ⟨C,hC,h⟩ := affine_uniform (zero_lt_one.trans ha.1) he hl
  have hp := Levy.c_pos ha
  have hc : 0 < cAlpha a * 2^(-1-a) * C := by positivity
  refine ⟨_,hc,fun t s ht hs hts hd x hx y hy => ?_⟩
  have hu : cAlpha a * 2^(-1-a) * C * (1+x+y) ≤
      ∫ r in Ioc 1 2, contrast a t s 1 x y r ∂nu a := by
    rw [mul_assoc _ C]
    exact (mul_le_mul_of_nonneg_left (h t s ht hs hts hd x hx y hy) (by positivity)).trans
      (levy_interval_bound ha (by unfold contrast wave; fun_prop) (fun _ => sq_nonneg _))
  refine ⟨?_,hu⟩
  by_contra hi
  rw [integral_undef hi] at hu
  exact (mul_pos hc (by positivity : (0:ℝ) < 1+x+y)).not_ge hu

lemma separated_levy (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hl : ε ≤ 1) :
    ∃ C > 0, Separated a ε C := by
  obtain ⟨c,hc,h⟩ := normalized_levy ha he hl
  refine ⟨c,hc,fun t s ht hs hts hd x hx y hy => ?_⟩
  obtain ⟨hi,hu⟩ := h t s ht hs hts hd x hx y hy
  have hb := (le_mul_of_one_le_right hc.le (show (1:ℝ) ≤ 1+x+y by linarith)).trans hu
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_mono_set (subset_univ _) |>.trans_eq (by rw [Measure.restrict_univ])

end Details

end Manuscript

#print axioms Manuscript.Details.normalized_levy
#print axioms Manuscript.Details.separated_levy

