import checks.SampleTime

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The exceptional low initial value in (4.9) under the joint law
from (4.5). Its coefficient is uniform in the small parameter h. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

open Laplace

def halfTime (h : ℝ) (b : ℝ × ℝ) := age h b.1 (ell h/2)
def lowSample (X Y : Path Ω) (a z h : ℝ) :=
  {b | log (observedGap X Y a z h (halfTime h) b) < -ell h / 10}

lemma Wide.half_in (hw : Wide a h) (b : ℝ × ℝ) (hb : b ∈ rect) :
    halfTime h b ∈ Icc 0 b.1 := by
  apply (hw.actual hb.1 _).1
  exact ⟨by linarith [hw.lower],by linarith [hw.lower,(hw.span hb.1).1]⟩

omit [IsProbabilityMeasure P] in
lemma low_meas (H : Twin N μ η X Y u u') (hw : Wide a h) (z) :
    NullMeasurableSet (lowSample X Y a z h) (sample.prod P) := by
  have ht : Measurable (halfTime h) := by unfold halfTime age; fun_prop
  exact nullMeasurableSet_lt
    (observation_meas H ht (fun b hb => (hw.half_in b hb).1) z h).log aemeasurable_const

omit [IsProbabilityMeasure P] in
lemma low_past (H : Twin N μ η X Y u u') (hw : Wide a h) (z)
    (b : ℝ × ℝ) (hb : b ∈ rect) :
    MeasurableSet[ℱ (halfTime h b)] {w | (b,w) ∈ lowSample X Y a z h} := by
  have ht := hw.half_in b hb
  exact measurableSet_lt (Laplace.read H ht.1 ht.2 hw.step.1 z b.2).log measurable_const

theorem low_probability (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) :
    (jointLaw P X Y μ η a z h).real (lowSample X Y a z h) ≤
      exp (-ell h/10) / floorGap a R D := by
  have hp := Laplace.floor_pos H.ha hd R
  have hn := (normalize q hd hz hy hm hw.step).2.1
  have hc := hp.trans_le hn
  let r := exp (-ell h/10)
  have hr : 0 < r := exp_pos _
  have he : sample univ = 1 := (ENNReal.toReal_eq_one_iff _).mp sample_size
  rw [measureReal_def,joint_at q hw.step.1 hc hw.half_in (low_meas H hw z) (low_past H hw z)]
  refine le_trans (ENNReal.toReal_mono (b := ENNReal.ofReal (r/floorGap a R D))
    ENNReal.ofReal_ne_top ?_) (ENNReal.toReal_ofReal (div_nonneg hr.le hp.le)).le
  have hu : ENNReal.ofReal (r/floorGap a R D) =
      ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (r/floorGap a R D) ∂sample := by
    rw [lintegral_const,he,mul_one]
  rw [hu]
  refine lintegral_mono_ae (rectangle.mono fun b hb => ?_)
  let A := {w | (b,w) ∈ lowSample X Y a z h}
  have hA : MeasurableSet A := ℱ.le _ _ (low_past H hw z b hb)
  have ht := hw.half_in b hb
  have hi := (Laplace.int H ht.1 ht.2 hb.1.2 hw.step.1 z b.2).integrableOn (s := A)
  have hu' : (∫ w in A, G X Y a z h b.1 b.2 (halfTime h b) w ∂P) ≤ r := by
    refine (setIntegral_mono_on hi (integrable_const r).integrableOn hA ?_).trans ?_
    · intro w hA'
      change log (G X Y a z h b.1 b.2 (halfTime h b) w) < -ell h/10 at hA'
      rcases le_or_gt (G X Y a z h b.1 b.2 (halfTime h b) w) 0 with hu|hu
      · exact hu.trans hr.le
      exact ((log_lt_iff_lt_exp hu).mp hA').le
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_of_le_one_left hr.le measureReal_le_one
  exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hu' hc.le).trans
    (div_le_div_of_nonneg_left hr.le hp hn))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Wide.half_in
#print axioms StableHeat.Growth.Sampling.low_meas
#print axioms StableHeat.Growth.Sampling.low_probability

