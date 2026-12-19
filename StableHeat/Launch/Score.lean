import StableHeat.Launch.Price

/-! The deterministic initial controls imply bounds for both terminal test choices. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}


variable {Q : Mix.Model a} {R' : ℝ}

lemma Regime.le_one (W : Regime a C n z h) : z ≤ 1 :=
  W.small.trans (exp_le_one_iff.mpr (by linarith [W.pos]))
lemma Regime.first_le (W : Regime a C n z h) : first z n ≤ z :=
  mul_le_of_le_one_right W.hz.le (exp_le_one_iff.mpr (by linarith [W.pos]))

lemma Prepared.score_le (J : Prepared a R z h ξ μ η) (U : Focus S h ξ T x)
    (W : Regime a C n z h) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) :
    tilt (first z n) 1 (difference μ η (cone a T x S)) (eval η (cone a T x S)) ≤
      upperSize a*z := by
  have hv : Data (cone a T x S) := infinite_data W.ha (U.time_pos W.hh) x
  refine (tilt_one (first_pos W.hz n) (nonneg ho hv) (eval_nn η hv.nn)).trans ?_
  linarith only [J.upper U ho W.ha W.hh,W.first_le]

lemma Prepared.score_ge (J : Prepared a R z h ξ μ η) (U : Focus S h ξ T x)
    (W : Regime a C n z h) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (hr : 0 < R)
    (hd : Roof a D) (hq : Reach Q R' n) (ht : t < T)
    (hs : (T-t)*exp (tick n) ≤ T-S) :
    seed a R D*z ≤ tilt (first z n) 1 (difference μ η (cone a T x S)) (eval η (backTest a n T x t S)) := by
  have hv : Data (cone a T x S) := infinite_data W.ha (U.time_pos W.hh) x
  have hu := upper_pos W.ha
  have he := (J.upper U ho W.ha W.hh).trans
    ((mul_le_of_le_one_right (sub_nonneg.mpr (upper_ge W.ha)) W.le_one).trans
      (sub_le_self _ zero_le_one))
  rw [seed,tilt,rpow_one,mul_assoc,div_mul_eq_mul_div]
  have hi := lower_pos W.ha hr
  have hz := W.hz
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (J.back U W.toPilot W.hh hd hq ht hs)))
    ((div_le_div_of_nonneg_right (J.lower U ho W.ha W.hh) (by positivity)).trans
      (gap_lower (first_pos hz n) (nonneg ho hv) he))
    (by positivity) (exp_pos _).le

structure Launch {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
    (_H : Twin N μ η X Y u v) (R S h ξ z : ℝ) (I : Ω → ℝ) : Prop where
  hR : 0 < R
  hs : 0 ≤ S
  endTime : S+h ≤ 1
  stake : Stake P ℱ S I
  ready : ∀ᵐ ω ∂P, 0 < I ω → Prepared a R z h ξ (X S ω) (Y S ω)

namespace Launch
variable (J : Launch H R S h ξ z I)
include J

omit [IsProbabilityMeasure P] in
lemma order (hh : 0 < h) :
    ∀ᵐ ω ∂P, (Y S ω : Measure ℝ) ≤ (X S ω : Measure ℝ) :=
  H.order.mono fun _ ho => ho S ⟨J.hs,(le_add_of_nonneg_right hh.le).trans J.endTime⟩

omit [IsProbabilityMeasure P] in
lemma capital_bd (U : Focus S h ξ T x) (W : Regime a C n z h) (K : Ω × ℝ → ℝ) :
    expected P (baseWeight I S K) (first z n) 1 (cone a T x) (cone a T x) X Y S ≤
      upperSize a*z := by
  have hf := cone_flow W.ha x (sub_pos.mp (U.time_pos W.hh))
  have hm := (H.read (first z n) 1 hf hf (show S ∈ Icc (0:ℝ) S from ⟨J.hs,le_rfl⟩)).mono
    (ℱ.le _) le_rfl
  have hn : 0 ≤ᵐ[P] score (first z n) 1 (cone a T x) (cone a T x) X Y S :=
    (J.order W.hh).mono fun _ ho => (tilt_pos _ (first_pos W.hz n)
      (nonneg ho (hf.data ⟨J.hs,le_rfl⟩)) _).le
  have he := J.stake.share hm hn (C := upperSize a*z)
    (by filter_upwards [J.ready,J.order W.hh] with ω hw ho; exact fun hi => (hw hi).score_le U W ho)
    (mul_nonneg (upper_pos W.ha).le W.hz.le)
  simpa only [expected,asset,payout,baseWeight,live_start,mul_one] using! he.le

end Launch
end StableHeat.Growth
