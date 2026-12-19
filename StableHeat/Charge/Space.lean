import StableHeat.Charge.Remainder
import StableHeat.Heat.Slopes

/-! Spatially integrated rates and the tangent bound for the extra charge. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


structure Scene (f g : ℝ → ℝ) : Prop where
  high : Slice f
  low : Slice g
  order : g ≤ᵐ[volume] f

def spread (V f g : ℝ → ℝ) := pair f V - pair g V
def budgetAt (a b k : ℝ) (V f g : ℝ → ℝ) (y : ℝ) :=
  price a b k (base a (g y) (V y)) (offset a (f y) (g y) (V y))
def extraAt (a b k : ℝ) (V W f g : ℝ → ℝ) (y : ℝ) :=
  fee a b k (base a (g y) (V y)) (offset a (f y) (g y) (V y)) (base a (g y) (W y))
def intensityAt (a b δ : ℝ) (V f g : ℝ → ℝ) :=
  ∫ y, budgetAt a b (slope δ (spread V f g)) V f g y
def premium (a b δ : ℝ) (V W f g : ℝ → ℝ) :=
  ∫ y, extraAt a b (slope δ (spread V f g)) V W f g y

lemma price_meas (a b) : Measurable (fun p : ℝ × ℝ × ℝ => price a b p.1 p.2.1 p.2.2) := by
  have h : Measurable (fun w : (ℝ × ℝ × ℝ) × ℝ =>
      charge b w.1.1 w.1.2.1 w.1.2.2 w.2) := by unfold charge loss gain weight; fun_prop
  exact h.stronglyMeasurable.integral_prod_right' (ν := nu a) |>.measurable

lemma fee_meas (a b) : Measurable (fun p : ℝ × ℝ × ℝ × ℝ =>
    fee a b p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : Measurable (fun w : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      extra b w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2) := by unfold extra gain weight; fun_prop
  exact h.stronglyMeasurable.integral_prod_right' (ν := nu a) |>.measurable

lemma offset_le (_ha : 0 < a) (hv : 0 ≤ v) (_hx : v ≤ x) (hy : 0 ≤ y) :
    offset a x v y ≤ base a x y :=
  mul_le_mul_of_nonneg_left (sub_le_self _ (root_nonneg a hv)) hy

lemma budget_bound (ha : a ∈ Ioo (1:ℝ) 2) (hb : Mode b) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hx : v ≤ x) (hy : 0 ≤ y) :
    price a b k (base a v y) (offset a x v y) ∈ Icc 0 (16*k^a*(x*y^a)) := by
  have hp := zero_lt_one.trans ha.1
  have hu := offset_nn hp hv hx hy
  refine ⟨price_nn _ hb hk _ hu,
    (price_bd ha hb hk (mul_nonneg hy (root_nonneg _ hv)) hu).trans
      ((mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg hk hu)
        (mul_le_mul_of_nonneg_left (offset_le hp hv hx hy) hk) hp.le)
        (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_)⟩
  rw [base,mul_rpow hk (mul_nonneg hy (root_nonneg _ (hv.trans hx))),
    mul_rpow hy (root_nonneg _ (hv.trans hx)),root_pow hp (hv.trans hx)]
  ring

lemma root_tangent (ha : 1 < a) (hv : 0 ≤ v) (hx : v ≤ x) :
    a*(root a v)^(a-1)*(root a x-root a v) ≤ x-v := by
  have hp := zero_lt_one.trans ha
  have he := slope_convex ha (root_nonneg _ hv) (root_order hp hv hx)
  rwa [root_pow hp hv,root_pow hp (hv.trans hx)] at he

lemma extra_le (ha : a ∈ Ioo (1:ℝ) 2) (hb : Mode b) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hx : v ≤ x) (hy : 0 ≤ y) (hz : y ≤ z)
    (hm : z^(a-1)-y^(a-1) ≤ C) :
    fee a b k (base a v y) (offset a x v y) (base a v z) ∈ Icc 0 (b*C*k*((x-v)*y)) := by
  have hp := zero_lt_one.trans ha.1
  have hu := root_nonneg a hv
  have ht := (fee_bound ha hb hk (mul_nonneg hy hu) (offset_nn hp hv hx hy)
    (mul_le_mul_of_nonneg_right hz hu)).2
  have he := sub_nonneg.mpr (rpow_le_rpow hy hz (sub_nonneg.mpr ha.1.le))
  refine ⟨ht.1,ht.2.trans ?_⟩
  rw [mul_rpow (hy.trans hz) hu,mul_rpow hy hu,← sub_mul,offset]
  have hh := mul_le_mul (root_tangent ha.1 hv hx) hm he (sub_nonneg.mpr hx)
  have := hb.pos
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ b*k*y by positivity)]

lemma slope_gap (hd : 0 < δ) (hx : 0 ≤ x) : slope δ x * x ≤ 1 := by
  rw [slope,div_mul_eq_mul_div,div_le_one (gap_pos hd hx)]
  have hu : (x+1)*exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]; exact add_one_le_exp x
  unfold gap; linarith

namespace Scene

lemma nn (h : Scene f g) (hV : Data V) : 0 ≤ spread V f g :=
  sub_nonneg.mpr (integral_mono_ae (h.low.integral hV.toBB) (h.high.integral hV.toBB)
    (h.order.mono fun _ hz => mul_le_mul_of_nonneg_right hz (hV.nn _)))

lemma budget (h : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hV : Data V) (hb : Mode b)
    (hk : 0 ≤ k) :
    Integrable (budgetAt a b k V f g) := by
  have hm : Measurable (budgetAt a b k V f g) := by
    refine (price_meas a b).comp (f := fun y =>
      (k,base a (g y) (V y),offset a (f y) (g y) (V y))) ?_
    have hf := h.high.meas; have hg := h.low.meas; have hw := hV.meas
    unfold base offset root; fun_prop
  refine ((h.high.integral (hV.pow (zero_lt_one.trans ha.1).le hV.nn)).const_mul
    (16*k^a)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [h.order] with y hy
  have he := budget_bound ha hb hk (h.low.nn y) hy (hV.nn y)
  rw [budgetAt,Real.norm_eq_abs,abs_of_nonneg he.1]; exact he.2

lemma intensity_nn (h : Scene f g) (hV : Data V) (hb : Mode b) (hd : 0 < δ)
    (ha : a ∈ Ioo (1:ℝ) 2) : 0 ≤ intensityAt a b δ V f g := by
  apply integral_nonneg_of_ae
  filter_upwards [h.order] with y hy
  exact (budget_bound ha hb (slope_pos hd (h.nn hV)).le (h.low.nn y) hy (hV.nn y)).1

lemma premium_bound (h : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hV : Data V) (hW : Data W)
    (hw : V ≤ W) (hb : Mode b) (hd : 0 < δ)
    (hm : ∀ y, W y^(a-1)-V y^(a-1) ≤ C) :
    Integrable (extraAt a b (slope δ (spread V f g)) V W f g) ∧
      premium a b δ V W f g ∈ Icc 0 (b*C) := by
  let k := slope δ (spread V f g)
  have hk : 0 ≤ k := (slope_pos hd (h.nn hV)).le
  have hc := (sub_nonneg.mpr (rpow_le_rpow (hV.nn 0) (hw 0) (sub_nonneg.mpr ha.1.le))).trans (hm 0)
  have he : Measurable (extraAt a b k V W f g) := by
    refine (fee_meas a b).comp (f := fun y =>
      (k,base a (g y) (V y),offset a (f y) (g y) (V y),base a (g y) (W y))) ?_
    have hf := h.high.meas; have hg := h.low.meas
    have h₁ := hV.meas; have h₂ := hW.meas
    unfold base offset root; fun_prop
  have hf := h.high.integral hV.toBB
  have hg := h.low.integral hV.toBB
  have hi : Integrable (fun y => b*C*k*((f y-g y)*V y)) := by
    simp only [sub_mul]; exact (hf.sub hg).const_mul _
  have hp := h.order.mono fun y hy =>
    extra_le ha hb hk (h.low.nn _) hy (hV.nn _) (hw y) (hm y)
  have hj : Integrable (extraAt a b k V W f g) := by
    refine hi.mono' he.aestronglyMeasurable ?_
    filter_upwards [hp] with y hy
    rw [extraAt,Real.norm_eq_abs,abs_of_nonneg hy.1]; exact hy.2
  refine ⟨hj,integral_nonneg_of_ae (hp.mono fun _ hy => hy.1),
    (integral_mono_ae hj hi (hp.mono fun _ hy => hy.2)).trans ?_⟩
  rw [integral_const_mul]
  simp only [sub_mul]
  rw [integral_sub hf hg,mul_assoc (b*C)]
  exact mul_le_of_le_one_right (mul_nonneg hb.pos.le hc) (slope_gap hd (h.nn hV))

end Scene
end StableHeat.Growth
