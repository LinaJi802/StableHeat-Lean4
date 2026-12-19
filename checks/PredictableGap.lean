import checks.FiberHistory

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

def earlyG (X Y : Path Ω) (μ η : State) (a z h t x : ℝ) (q : Ω × Mark) :=
  ENNReal.ofReal (Laplace.score a z (t+h) x q.2.1 (preState X (q.2.1,q.1)) (preState Y (q.2.1,q.1)) /
    Laplace.start μ η a z h t x)

def earlyGap (X Y : Path Ω) (a h t x : ℝ) (q : ℝ × Ω) :=
  difference (preState X q) (preState Y q) (cone a (t+h) x q.1)

def earlyB (X Y : Path Ω) (u u' : Density Ω) (a h t x : ℝ) (q : Ω × Mark) :=
  boost (earlyGap X Y a h t x (q.2.1,q.1))
    (dx a (cone a (t+h) x q.2.1) (u q.2.1 q.1) (u' q.2.1 q.1) q.2.2.1) q.2.2.2

def earlyChange (X Y : Path Ω) (u u' : Density Ω) (a b h t x : ℝ) (q : Ω × Mark) :=
  ENNReal.ofReal (exp (-(bg a (cone a (t+h) x q.2.1) (u' q.2.1 q.1) q.2.2.1 * q.2.2.2)) *
    (1+b*earlyB X Y u u' a h t x q))

omit [IsProbabilityMeasure P] in
lemma earlyG_mark (H : Twin N μ η X Y u u') (z h t x : ℝ) :
    MarkTest ℱ (earlyG X Y μ η a z h t x) := by
  let _ := pred ℱ
  have hu (U : Path Ω) (hu : Measurable (preState U)) :=
    Laplace.moving H.ha hu (measurable_const (a := t+h)) (measurable_const (a := x))
      (past_time ℱ)
  exact ((((hu Y (predictable_state H.low H.ha)).sub
    (hu X (predictable_state H.high H.ha))).div_const z).div_const
      (Laplace.start μ η a z h t x)).ennreal_ofReal.comp measurable_fst

omit [IsProbabilityMeasure P] in
lemma pre_eval (H : Segment N μ X u T) (ha : a ∈ Ioo (1:ℝ) 2) (h t x : ℝ) :
    Measurable[pred ℱ] (fun q => SPDE.eval (preState X q) (cone a (t+h) x q.1)) := by
  let _ := pred ℱ
  have hu := Laplace.moving ha (predictable_state H ha)
    (measurable_const (a := t+h)) (measurable_const (a := x)) (past_time ℱ)
  simpa only [transform,Real.log_exp,neg_neg] using
    (show Measurable (fun q => -Real.log (transform (cone a (t+h) x q.1) (preState X q))) from hu.log.neg)

omit [IsProbabilityMeasure P] in
lemma earlyGap_meas (H : Twin N μ η X Y u u') (h t x : ℝ) :
    Measurable[pred ℱ] (earlyGap X Y a h t x) := by
  let _ := pred ℱ
  exact (pre_eval H.high H.ha h t x).sub (pre_eval H.low H.ha h t x)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.earlyG_mark
#print axioms StableHeat.Growth.Sampling.pre_eval
#print axioms StableHeat.Growth.Sampling.earlyGap_meas

