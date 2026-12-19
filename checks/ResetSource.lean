import checks.ResetBounds

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE (Field lap Test mollify smoothen Lap eta eta_one eta_limit eta_test)

def linearSource (a : ℝ) (u v : SpaceTime) (t x : ℝ) := a * u t x ^ (a-1) * v t x

lemma source_field (ha : 1 < a) (hu : Field u) (hv : Field v) (hn : ∀ t x, 0 ≤ u t x) :
    Field (linearSource a u v) := by
  have hp := hu.power (sub_nonneg.mpr ha.le) hn
  obtain ⟨C,hC,hc⟩ := hp.bound
  obtain ⟨D,hD,hd⟩ := hv.bound
  refine ⟨(measurable_const.mul hp.meas).mul hv.meas,fun t =>
    (continuous_const.mul (hp.space t)).mul (hv.space t),fun x =>
    (continuous_const.mul (hp.time x)).mul (hv.time x),
    |a| * C * D,by positivity,fun t x => ?_⟩
  rw [linearSource,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hc t x) (abs_nonneg _)) (hd t x)
    (abs_nonneg _) (by positivity)

def sourceAt (s a L : ℝ) (f : ℝ → ℝ) :=
  linearSource a (resetTime s (Y a L f)) (resetTime s (B a L f))

variable (H : Input a L f)
include H

lemma Input.sourceAt_field (hL : 0 < L) (hs : 0 < s) : Field (sourceAt s a L f) :=
  source_field H.ha.1 (H.resetY_field hs) (H.resetB_field hL hs)
    (fun t => H.nn (add_pos_of_nonneg_of_pos (le_max_right t 0) hs))

lemma Input.resetB_eq (hs : 0 < s) :
    SPDE.Duhamel (resetTime s (B a L f)) (sourceAt s a L f) := by
  obtain ⟨c,hc,hF⟩ := H.rateAt_control
  have h := source_restart Free.kernel hF (k_rate hc) H.B_evolves hs
  simpa only [resetTime,variation,rateAt,neg_neg] using! h

lemma Input.resetB_form (hs : 0 < s) (t) :
    resetTime s (B a L f) t = fun x => P t (B a L f s) x - J (sourceAt s a L f) t x := by
  rcases le_total 0 t with ht|ht
  · simpa only [resetTime_zero] using funext (H.resetB_eq hs t ht)
  · simp only [resetTime,max_eq_right ht,zero_add,P_nonpos ht,J,Ioc_eq_empty_of_le ht,
      Measure.restrict_empty,integral_zero_measure,sub_zero]

end StableHeat.Mix

#print axioms StableHeat.Mix.source_field
#print axioms StableHeat.Mix.Input.sourceAt_field
#print axioms StableHeat.Mix.Input.resetB_eq
#print axioms StableHeat.Mix.Input.resetB_form

