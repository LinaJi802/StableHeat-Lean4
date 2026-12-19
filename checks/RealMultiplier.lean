import checks.GapProcess

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace

omit m [IsProbabilityMeasure P] in
lemma priorG_div (X Y : Path Ω) (a z h t x B s : ℝ) (w : Ω) :
    priorG X Y a (z*B) h t x s w = priorG X Y a z h t x s w/B := by
  unfold priorG Laplace.score
  ring

lemma G_intensity (H : Twin N μ η X Y ξ ξ') (ht : t ≤ 1) (z h x) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂intensity a, p.1 ∈ Ioc 0 t →
      G X Y a z h t x p.1 w = priorG X Y a z h t x p.1 w := by
  filter_upwards [prior_ae H.high zero_le_one,prior_ae H.low zero_le_one] with w hx hy
  filter_upwards [from_time hx ht a,from_time hy ht a] with p h₁ h₂ hs
  simp only [G,priorG,h₁ hs,h₂ hs]

lemma G_multiply (q : Share H z) (ht : t ≤ 1) (hh : 0 < h)
    (he : 0 < Laplace.start μ η a z h t x) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ∈ Ioc 0 t → N.N w {p} ≠ 0 →
      G X Y a (z*Laplace.start μ η a z h t x) h t x p.1 w =
      priorG X Y a (z*Laplace.start μ η a z h t x) h t x p.1 w *
        (earlyChange X Y ξ ξ' a 1 h t x (w,p)).toReal := by
  filter_upwards [H.high.cadlag,H.low.cadlag,bounds q ht hh x,ratio_marks q ht hh he]
    with w hx hy hg hm p hp hn
  have hv := left_floor H.ha hh hp hx hy (z := z) (x := x) (fun _ hs => (hg _ hs).1)
  have hu : 0 ≤ priorG X Y a z h t x p.1 w := by
    simpa only [priorG,beforeG,pre_eq hx hp.1,pre_eq hy hp.1] using hv
  have hm' : ratioG X Y μ η a z h t x p.1 w =
      earlyG X Y μ η a z h t x (w,p) * earlyChange X Y ξ ξ' a 1 h t x (w,p) := by
    by_contra h
    exact hn (measure_mono_null (singleton_subset_iff.mpr (fun h' => h (h' hp))) (ae_iff.mp hm))
  have heq := congrArg ENNReal.toReal hm'
  rw [G_div,priorG_div]
  rw [ratioG,ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (hg _ (Ioc_subset_Icc_self hp)).1 he.le)] at heq
  change _ = (ENNReal.ofReal (priorG X Y a z h t x p.1 w / _)).toReal * _ at heq
  rwa [ENNReal.toReal_ofReal (div_nonneg hu he.le)] at heq

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.G_intensity
#print axioms StableHeat.Growth.Sampling.Quadratic.G_multiply

