import StableHeat.Force.Point

/-! Localizing the coefficient estimate with a broad Gaussian. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma charge_point (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) (hx : v ≤ x)
    (hy : 0 ≤ y) (hk : 1 ≤ k) (hL : 0 < L) (he : y ≤ L)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 ≤ w) (ht : y ≤ d ∨ 1 ≤ b*w) :
    k*((x-v)*y) ≤ (k*d+2*L)*(x-v) + 2*L*b*(v*w) +
      rateFactor a L * price a (7/8) k (base a v y) (offset a x v y) := by
  have hp := zero_lt_one.trans ha.1
  have hk' := zero_le_one.trans hk
  have hh := sub_nonneg.mpr hx
  have hi := mul_nonneg (rateFactor_pos ha hL).le
    (price_nn a mode7 hk' (base a v y) (offset_nn hp hv hx hy))
  have h₁ := mul_nonneg (mul_nonneg hk' hd) hh
  have h₂ := mul_nonneg hL.le hh
  have h₃ := mul_nonneg (mul_nonneg hL.le hb) (mul_nonneg hv hw)
  rcases ht with h|h
  · linarith only [hi,h₂,h₃,mul_le_mul_of_nonneg_left h (mul_nonneg hk' hh)]
  rcases le_total (L*root a x) (k*offset a x v y) with hu|hu
  · linarith only [h₁,h₂,h₃,costly ha hv hx hy hk hL he hu]
  · linarith only [h₁,hi,cheap ha hv hx hy hk hu,
      mul_le_mul_of_nonneg_left h (mul_nonneg hL.le hv)]

lemma Scene.local_bound (H : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hV : Data V) (hW : Data W) (hk : 1 ≤ k) (hL : 0 < L) (he : ∀ y, V y ≤ L)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : ∀ y, V y ≤ d ∨ 1 ≤ b*W y) :
    k*spread V f g ≤ (k*d+2*L)*(total f-total g) + 2*L*b*pair g W +
      rateFactor a L * ∫ y, budgetAt a (7/8) k V f g y := by
  have hf : Integrable (fun y => (f y-g y)*V y) := by
    simp only [sub_mul]; exact (H.high.integral hV.toBB).sub (H.low.integral hV.toBB)
  have hh := H.equity.int.const_mul (k*d+2*L)
  have hw := (H.low.integral hW.toBB).const_mul (2*L*b)
  have hj := (H.budget ha hV mode7 (zero_le_one.trans hk)).const_mul (rateFactor a L)
  rw [H.expand hV.toBB,← integral_const_mul,total,total,← integral_sub H.high.int H.low.int,pair,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add hh hw,
    ← integral_add (f := fun y => (k*d+2*L)*(f y-g y)+2*L*b*(g y*W y)) (hh.add hw) hj]
  refine integral_mono_ae (hf.const_mul k) ((hh.add hw).add hj) ?_
  filter_upwards [H.order] with y hy
  exact charge_point ha (H.low.nn y) hy (hV.nn y) hk hL (he y) hb hd (hW.nn y) (ht y)

lemma sufficient (hd : 0 < δ) (hD : δ ≤ D) (hu : D ≤ 1/4) :
    1 ≤ slope δ D ∧ 1/4 ≤ slope δ D*D := by
  have hp := hd.trans_le hD
  have hh : gap δ D ≤ δ + D := add_le_add le_rfl (jump_small hp.le).2
  have hi := gap_pos hd hp.le
  rw [slope,le_div_iff₀ hi,div_mul_eq_mul_div,le_div_iff₀ hi]
  constructor
  · linarith [add_one_le_exp (-D)]
  · linarith [mul_le_mul_of_nonneg_right
      (show 3/4 ≤ exp (-D) by linarith [add_one_le_exp (-D)]) hp.le]

lemma Scene.required (H : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hV : Data V) (hW : Data W) (hL : 0 < L) (he : ∀ y, V y ≤ L)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : ∀ y, V y ≤ d ∨ 1 ≤ b*W y)
    (hδ : 0 < δ) (hx : δ ≤ spread V f g) (hu : spread V f g ≤ 1/4)
    (h₁ : d*(total f-total g) ≤ spread V f g/32)
    (h₂ : L*(total f-total g) ≤ 1/64) (h₃ : L*b*pair g W ≤ 1/64) :
    1/8 ≤ rateFactor a L * intensityAt a (7/8) δ V f g := by
  let k := slope δ (spread V f g)
  have hp := sufficient hδ hx hu
  have hh : k*spread V f g ≤ 1 := slope_gap hδ (H.nn hV)
  have hn : 0 ≤ k := zero_le_one.trans hp.1
  unfold intensityAt
  linarith only [hp.2,hh,H.local_bound ha hV hW hp.1 hL he hb hd ht,
    mul_le_mul_of_nonneg_left h₁ hn,h₂,h₃]

end StableHeat.Growth
