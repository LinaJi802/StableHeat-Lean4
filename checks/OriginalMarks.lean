import checks.FiniteCorrection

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
local notation "V₁" => cone a (t+h) x
local notation "X₁" => Laplace.G X Y a 1 h t x
local notation "X₀" => priorG X Y a 1 h t x
local notation "Y₁" => currentExp Y V₁
local notation "Y₀" => previousExp Y V₁
local notation "J₁" => gapJump a X Y ξ ξ' 1 h t x
local notation "K₁" => expJump a Y V₁ ξ'
local notation "E₁" => earlyB X Y ξ ξ' a h t x
local notation "R₁" => earlyChange X Y ξ ξ' a 1 h t x
local notation "P₁" => fiber P X Y μ η a z h t x

lemma original_marks (H : Twin N μ η X Y ξ ξ') (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ∈ Ioc 0 t → N.N w {p} ≠ 0 →
      updates X₀ Y₀ J₁ K₁ E₁ R₁ (w,p) := by
  have hj := gap_process H ht hh 1 x
  filter_upwards [synchronous H H.ha,H.high.cadlag,H.low.cadlag,hj.points.jumps]
    with w hu hx hy hm p hp hn
  have hc := hu p (hp.2.trans ht.2) hn
  have hv : 0 ≤ beforeB X Y ξ ξ' a h t x w p := by
    rcases (hc.nonnegative_gap H.ha hh hp.2 x).eq_or_lt with he|he
    · simp [beforeB,boost,← he]
    exact (hc.toPaired.relative H.ha hh hp.2 he).1
  have hw : 0 ≤ E₁ (w,p) := by
    simpa only [beforeB,beforeGap,earlyB,earlyGap,pre_eq hx hp.1,pre_eq hy hp.1] using hv
  have hr : (R₁ (w,p)).toReal = exp (-shock a V₁ ξ' (w,p)) * (1+E₁ (w,p)) := by
    simp only [earlyChange,one_mul,shock]
    exact ENNReal.toReal_ofReal (by positivity)
  unfold updates
  rw [hr]
  refine ⟨hw,by positivity,?_,?_⟩
  · rw [← hm p hp hn,pastValue,add_sub_cancel,
      hc.multiplier H.ha hh hp.2 x 1]
    simp only [beforeG,priorG,changeAt,one_mul,earlyB,earlyGap,beforeB,beforeGap,shock,
      pre_eq hx hp.1,pre_eq hy hp.1]
  unfold expJump
  ring

lemma original_off (H : Twin N μ η X Y ξ ξ') (ht : t ≤ 1) :
    ∀ᵐ w ∂P, ∀ s ∈ Ioc 0 t, (∀ p : Mark, p.1 = s → N.N w {p} = 0) →
      X₁ s w = X₀ s w ∧ Y₁ s w = Y₀ s w := by
  filter_upwards [H.high.cadlag,H.low.cadlag,segment_off_atoms H.high zero_le_one,
    segment_off_atoms H.low zero_le_one] with w hx hy h₁ h₂ s hs hn
  have hu := Ioc_subset_Ioc_right ht hs
  simp only [G,priorG,currentExp,previousExp,pre_eq hx hs.1,pre_eq hy hs.1,
    h₁ _ hu hn,h₂ _ hu hn,and_self]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.original_marks
#print axioms StableHeat.Growth.Sampling.Quadratic.original_off

