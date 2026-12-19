import checks.GeometricSeries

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

def lowBandTerm (P : Measure Ω) (U : Ω → ℝ) (d b : ℝ) (j : ℕ) :=
  ((1/2:ℝ)^j*b)^d * P.real (band U ((1/2:ℝ)^j*b))

def highBandTerm (P : Measure Ω) (U : Ω → ℝ) (d b : ℝ) (j : ℕ) :=
  ((2:ℝ)^j*b)^d * P.real (band U ((2:ℝ)^(j+1)*b))

lemma lower_series (hm : Measurable U) (hd : 0 < d) (hb : 0 < b)
    (hs : Summable (lowBandTerm P U d b)) :
    (∫ w, low d b (U w) ∂P) ≤ ∑' j, lowBandTerm P U d b j := by
  have he := (power_series (by norm_num : (0:ℝ) < 1/2) hb
    (rpow_lt_one (by norm_num) (by norm_num) hd)).summable
  let F (j : ℕ) := ∫ w, low d ((1/2:ℝ)^j*b) (U w) ∂P
  have ht : F 0 = ∫ w, low d b (U w) ∂P := by simp [F]
  rw [← ht]
  refine iterate_sum he hs ?_ ?_
  · intro j
    have hk : 0 < (1/2:ℝ)^j*b := by positivity
    exact (integral_mono (low_int hm hd.le hk.le) (integrable_const _)
      (fun w => low_le hd.le hk.le (U w))).trans_eq (by simp)
  intro j
  have hk := low_step P hm hd (by positivity : 0 < (1/2:ℝ)^j*b)
  unfold F lowBandTerm
  rw [show (1/2:ℝ)^(j+1)*b = (1/2:ℝ)^j*b/2 by rw [pow_succ]; ring,
    mul_comm (((1/2:ℝ)^j*b)^d)]
  exact hk

lemma upper_series (hm : Measurable U) (hd : d < 0) (hb : 0 < b)
    (hs : Summable (highBandTerm P U d b)) :
    (∫ w, high d b (U w) ∂P) ≤ ∑' j, highBandTerm P U d b j := by
  have he := (power_series (by norm_num : (0:ℝ) < 2) hb
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) hd)).summable
  let F (j : ℕ) := ∫ w, high d ((2:ℝ)^j*b) (U w) ∂P
  have ht : F 0 = ∫ w, high d b (U w) ∂P := by simp [F]
  rw [← ht]
  refine iterate_sum he hs ?_ ?_
  · intro j
    have hk : 0 < (2:ℝ)^j*b := by positivity
    exact (integral_mono (high_int hm hd.le hk) (integrable_const _)
      (fun w => high_le hd.le hk (U w))).trans_eq (by simp)
  intro j
  have hk := high_step P hm hd (by positivity : 0 < (2:ℝ)^j*b)
  unfold F highBandTerm
  rw [pow_succ',mul_assoc (2:ℝ) ((2:ℝ)^j) b,mul_comm (((2:ℝ)^j*b)^d)]
  exact hk

end Details

end Manuscript

#print axioms Manuscript.Details.lower_series
#print axioms Manuscript.Details.upper_series

