import checks.MomentSeries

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

def lowMajorant (s Q d b : ℝ) (j : ℕ) :=
  ((1/2:ℝ)^j*b)^(d+Q) + s^(Q+d/2)*((1/2:ℝ)^j*b)^(d/2)

def lowFactor (Q d : ℝ) := max (factor (1/2) (d+Q)) (factor (1/2) (d/2))

lemma sum_lowMajorant (hs : 0 < s) (hb : 0 < b) (hQ : 0 ≤ Q) (hd : 0 < d) :
    Summable (lowMajorant s Q d b) ∧
    (∑' j, lowMajorant s Q d b j) ≤
      lowFactor Q d * (b^(d+Q) + s^(Q+d/2)*b^(d/2)) := by
  have hx := power_series (by norm_num : (0:ℝ) < 1/2) hb
    (rpow_lt_one (by norm_num) (by norm_num) (add_pos_of_pos_of_nonneg hd hQ))
  have hy := power_series (by norm_num : (0:ℝ) < 1/2) hb
    (rpow_lt_one (by norm_num) (by norm_num) (half_pos hd))
  have hsum := hx.add (hy.mul_left (s^(Q+d/2)))
  refine ⟨hsum.summable,hsum.tsum_eq.trans_le ?_⟩
  rw [mul_add,mul_left_comm (s^(Q+d/2))]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

omit [IsProbabilityMeasure P] in
lemma low_term_comparison (hw : Windows P U s Q e C)
    (hs : 0 < s) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hd : 0 < d) (hl : ∀ t ≥ (1:ℝ), (1+log t)^e ≤ L*t^(d/2)) (ht : 0 < t) :
    t^d * P.real (band U t) ≤ C*L*(t^(d+Q)+s^(Q+d/2)*t^(d/2)) := by
  have hh := zero_le_one.trans hL
  rw [mul_comm (t^d),mul_add]
  rcases le_total s t with h|h
  · refine (mul_le_mul_of_nonneg_right (hw.big t h)
      (rpow_nonneg ht.le d)).trans ?_
    refine (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [rpow_add ht]
    calc
      C*t^Q*t^d = C*(t^d*t^Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hL) (by positivity)
  refine (hw.below hs hQ hC hL hd hl le_rfl ⟨ht,h⟩).trans ?_
  rw [mul_assoc (C*L)]
  exact le_add_of_nonneg_left (by positivity)

end Details

end Manuscript

#print axioms Manuscript.Details.sum_lowMajorant
#print axioms Manuscript.Details.low_term_comparison

