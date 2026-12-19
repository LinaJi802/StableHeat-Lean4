import StableHeat.Force.Range

/-! Intensity forced by a small value of the background on the late sampling period. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}


lemma Scene.bound (H : Scene f g) (hV : BB V) (he : ∀ y, V y ≤ C) :
    spread V f g ≤ C*(total f-total g) := by
  rw [H.expand hV,total,total,← integral_sub H.high.int H.low.int,← integral_const_mul]
  have hi : Integrable (fun y => (f y-g y)*V y) := by
    simp only [sub_mul]; exact (H.high.integral hV).sub (H.low.integral hV)
  refine integral_mono_ae hi (H.equity.int.const_mul C) ?_
  filter_upwards [H.order] with y hy
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (he y) (sub_nonneg.mpr hy)

def tax (a : ℝ) := 16/floorRate a
lemma tax_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < tax a := div_pos (by norm_num) (floor_pos ha)

namespace Regime
variable (U : Regime a C n z h)
include U

lemma small_gap (H : Scene f g) (ht : late h n ≤ t)
    (hm : total f-total g ≤ 2*target a C z h) (x) :
    gap (first z n) (spread (infiniteTest a t x) f g) ≤ exp (59/50*n)*cutoff z n :=
  U.threshold ((H.bound (infinite_data U.ha (U.last_pos.trans_le ht) _).toBB
    (U.top (U.last_pos.trans_le ht) x)).trans (U.mass ht hm))

lemma force (H : Scene f g) (ht : late h n ≤ t)
    (hm : total f-total g ≤ 2*target a C z h)
    (hg : exp (-n)*cutoff z n ≤ gap (first z n) (spread (infiniteTest a t x) f g))
    (hw : pair g (cloud t x) ≤ narrow a n t) :
    1 ≤ tax a * exp (-891*tick n) * t *
      intensityAt a (7/8) (first z n) (infiniteTest a t x) f g := by
  have hp := U.last_pos.trans_le ht
  have hV := infinite_data U.ha hp x
  have he := H.bound hV.toBB (U.top hp x)
  have hh := U.tiny ht hm
  have h₀ : exp (-n)*cutoff z n ≤ first z n + spread (infiniteTest a t x) f g :=
    hg.trans (add_le_add le_rfl (jump_small (H.nn hV)).2)
  have hj := first_pos U.hz n
  have hi := H.required U.ha hV (cloud_data _ _) (speed_pos _ _ hp) (U.top hp x)
    (exp_pos _).le (excess_pos _ _ hp).le (U.tail hp x) hj
    (by linarith only [h₀,U.first_small]) (by linarith only [he,hh])
    (by linarith only [h₀,U.first_small,U.tail_mass ht hm]) hh (U.near hp hw)
  have h₂ := mul_le_mul_of_nonneg_right (rate_scale U.ha U.hl U.pos.le hp)
    (H.intensity_nn hV mode7 hj U.ha)
  unfold tax
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [hi,h₂]

lemma cloudy (ht : 0 < t) (hx : narrow a n t ≤ y) :
    exp (-(demand a n t*y)) ≤ exp (-n) := by
  rw [exp_le_exp,neg_le_neg_iff]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (demand_pos _ _ ht).le)
  rw [demand,narrow,mul_mul_mul_comm,negative_cancel ht,mul_one,← exp_add,
    show 1000*tick n + -999*tick n = tick n by ring]
  exact U.linear

end Regime
end StableHeat.Growth
