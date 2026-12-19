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

def highMajorant (e : ℝ) (j : ℕ) := (2:ℝ)^((j:ℝ)*e)

lemma sum_highMajorant (he : e < 0) :
    HasSum (highMajorant e) (factor 2 e) := by
  have hu : highMajorant e = fun n : ℕ => ((2:ℝ)^e)^n := by
    ext n
    rw [highMajorant,mul_comm (n:ℝ),rpow_mul_natCast (by norm_num)]
  rw [hu]; exact hasSum_geometric_of_lt_one (by positivity)
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) he)

omit [IsProbabilityMeasure P] in
lemma high_term_comparison (hw : Windows P U s Q e C)
    (hs : 0 < s) (hb : s ≤ b) (d : ℝ) (j : ℕ) :
    highBandTerm P U d b j ≤ C*2^Q*b^(d+Q)*highMajorant (d+Q) j := by
  have hp := hs.trans_le hb
  have ht : b ≤ (2:ℝ)^j*b :=
    le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
  have hu := hp.trans_le ht
  unfold highBandTerm highMajorant
  rw [pow_succ',mul_assoc (2:ℝ) ((2:ℝ)^j) b]
  refine (mul_le_mul_of_nonneg_left (hw.big (2*(2^j*b)) (by linarith))
    (rpow_nonneg hu.le d)).trans_eq ?_
  rw [rpow_natCast_mul (by norm_num),mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le,
    mul_rpow (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j) hp.le,
    mul_rpow (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j) hp.le,
    rpow_add hp,rpow_add (by positivity : 0 < (2:ℝ)^j)]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.sum_highMajorant
#print axioms Manuscript.Details.high_term_comparison

