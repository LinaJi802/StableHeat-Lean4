import checks.PredictableFactor

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint
variable {ρ β W : Ω × Mark → ℝ≥0∞}
variable [IsProbabilityMeasure P] {H : Twin N μ η X Y u u'}
open Laplace

lemma from_time {R₁ : ℝ → Prop} (hr : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), R₁ s)
    (ht : t ≤ T) (a : ℝ) :
    ∀ᵐ p ∂intensity a, p.1 ∈ Ioc 0 t → R₁ p.1 := by
  rw [ae_restrict_iff' measurableSet_Ioc] at hr
  exact Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_of_ae (hr.mono fun _ he hs => he (Ioc_subset_Ioc_right ht hs)))

lemma ratio_intensity (H : Twin N μ η X Y u u') (ht : t ≤ 1) (z h x) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂intensity a, p.1 ∈ Ioc 0 t →
      ratioG X Y μ η a z h t x p.1 w = earlyG X Y μ η a z h t x (w,p) := by
  filter_upwards [prior_ae H.high zero_le_one,prior_ae H.low zero_le_one] with w hx hy
  filter_upwards [from_time hx ht a,from_time hy ht a] with p h₁ h₂ hs
  simp only [ratioG,G,earlyG,h₁ hs,h₂ hs]

lemma ratio_marks (q : Share H z) (ht : t ≤ 1) (hh : 0 < h)
    (he : 0 < Laplace.start μ η a z h t x) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂N.N w, p.1 ∈ Ioc 0 t →
      ratioG X Y μ η a z h t x p.1 w =
        earlyG X Y μ η a z h t x (w,p) * earlyChange X Y u u' a 1 h t x (w,p) := by
  filter_upwards [all_multipliers H H.ha,N.simple_marks,H.high.cadlag,H.low.cadlag,
    bounds q ht hh x] with w hw hs hx hy hg
  filter_upwards [hs] with p hp hr
  have h₀ := left_floor H.ha hh hr hx hy (z := z) (x := x) (fun _ h₁ => (hg _ h₁).1)
  rw [ratioG,hw p (hr.2.trans ht) (hp.2.1.trans_ne one_ne_zero) h t hh hr.2 x z,
    mul_div_right_comm,ENNReal.ofReal_mul (div_nonneg h₀ he.le)]
  simp only [earlyG,earlyChange,earlyB,earlyGap,pre_eq hx hr.1,pre_eq hy hr.1,beforeG,
    changeAt,beforeB,beforeGap]

theorem fiber_balance (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (he : 0 < Laplace.start μ η a z h t x) :
    Balance N (fiber P X Y μ η a z h t x) t (earlyChange X Y u u' a 1 h t x) := by
  simpa only [mul_one] using
    (first_balance N ht.1).transfer (fiber_history q ht hh he) (earlyG_mark H z h t x)
      (earlyChange_mark H 1 h t x) (ratio_intensity H ht.2 z h x) (ratio_marks q ht.2 hh he)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.ratio_intensity
#print axioms StableHeat.Growth.Sampling.ratio_marks
#print axioms StableHeat.Growth.Sampling.fiber_balance

