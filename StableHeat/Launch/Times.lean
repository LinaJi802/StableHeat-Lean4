import StableHeat.Launch.Score

/-! Scheduling the switch and the final band of observations. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


def start (T h n : ℝ) := T-h*exp (-n)
def beginBand (T h n : ℝ) := T-2*late h n
def endBand (T h n : ℝ) := T-late h n

def savingSeed (a R D : ℝ) := min 1 (exp (-1)*seed a R D/4)
lemma savingSeed_pos (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < R) (D) : 0 < savingSeed a R D :=
  lt_min zero_lt_one (div_pos (mul_pos (exp_pos _) (seed_pos ha hr D)) (by norm_num))
lemma savingSeed_le (a R D) : savingSeed a R D ≤ 1 := min_le_left _ _

namespace Regime
variable (Reg : Regime a C n z h)
include Reg

lemma activation (U : Focus S h ξ T x) : S ≤ start T h n := by
  have hu := add_one_le_exp n
  have ht : exp (-n) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Reg.hn])
  unfold start
  linarith only [mul_le_mul_of_nonneg_left ht Reg.hh.le,U.lower]

lemma band_gap : 2*late h n * exp (tick n) ≤ h*exp (-n) := by
  rw [late,← mul_assoc,mul_assoc (2*h),mul_comm 2 h,mul_assoc h,← exp_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Reg.absorb (by
    unfold tick; linarith [Reg.pos] : tick n + (-(103/100)*n + tick n) ≤ -n))) Reg.hh.le
  exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le

lemma middle (T) : start T h n ≤ beginBand T h n := by
  have hu := (le_mul_of_one_le_right
    (mul_nonneg (by norm_num) Reg.last_pos.le) (one_le_exp_iff.mpr Reg.tickPositive.le)).trans Reg.band_gap
  exact sub_le_sub_left hu T

lemma latest (T) : endBand T h n < T := sub_lt_self T Reg.last_pos
lemma start_lt (T) : start T h n < T := sub_lt_self T (mul_pos Reg.hh (exp_pos _))

lemma ordered (T) : beginBand T h n ≤ endBand T h n :=
  sub_le_sub_left (by linarith [Reg.last_pos]) T

lemma time (ht : t ∈ Icc (beginBand T h n) (endBand T h n)) :
    t < T ∧ late h n ≤ T-t ∧ start T h n ≤ cutTime n T t := by
  have ht₁ : T-t ≤ 2*late h n := by have := ht.1; unfold beginBand at this; linarith
  have ht₂ : late h n ≤ T-t := by have := ht.2; unfold endBand at this; linarith
  refine ⟨ht.2.trans_lt (Reg.latest T),ht₂,sub_le_sub_left ?_ T⟩
  exact (mul_le_mul_of_nonneg_right ht₁ (exp_pos _).le).trans Reg.band_gap

end Regime

lemma Meter.base_stake (k : Meter P ℱ S T K) (hp : Stake P ℱ S I) (hs : s ∈ Icc S T) :
    Budget P (fun ω => baseWeight I S K (ω,s)) 1 := by
  have hm := hp.meas.mul ((k.live_meas).comp (measurable_id'.prodMk (measurable_const (a := s))))
  refine hp.budget.mono hm (hp.nn.mono fun _ hw => mul_nonneg hw (exp_pos _).le) ?_
  filter_upwards [hp.nn,k.paths] with ω hw hv
  exact mul_le_of_le_one_right hw (exp_le_one_iff.mpr (neg_nonpos.mpr (hv.2.1 s hs)))

end StableHeat.Growth

