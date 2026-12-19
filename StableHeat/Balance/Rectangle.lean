import StableHeat.Balance.Triangle

/-! Fubini on the full rectangle, obtained from the two characteristic
triangles and the contribution entering from the top. -/
noncomputable section
namespace StableHeat.Balance
open Real Set Filter Topology MeasureTheory
variable {F R : ℝ → ℝ → ℝ} {C τ T x y s : ℝ}

def top (R : ℝ → ℝ → ℝ) (T : ℝ) (p : ℝ × ℝ) := R p.2 (T+p.1-p.2)
def amount (R : ℝ → ℝ → ℝ) (τ T h : ℝ) := ∫ r in Ioc τ T, R r h

namespace Transport
variable (b : Transport F R C)
include b

lemma edge_int (hs : 0 ≤ s) (hx : 0 < x) (y) : IntegrableOn (F s) (Ioc x y) := by
  refine IntegrableOn.of_bound (by finiteness) (b.meas s hs).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have he := b.bound s hs r (hx.trans hr.1)
  rw [Real.norm_eq_abs,abs_of_nonneg he.1]; exact he.2

lemma top_int (hτ : 0 ≤ τ) (ht : τ ≤ T) (hx : 0 < x) (y) :
    Integrable (top R T) ((segment x y).prod (segment τ T)) := by
  have hm : Measurable (top R T) := b.source.comp
    (measurable_snd.prodMk ((measurable_const.add measurable_fst).sub measurable_snd))
  apply Budget.prod_int hm (integrable_const C)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  have hp := hx.trans hh.1
  obtain ⟨hi,he⟩ := b.along τ hτ T ht h hp
  refine ⟨?_,hi,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact b.pos _ _ (sub_pos.mpr (hr.2.trans_lt (lt_add_of_pos_right _ hp)))
  · simp only [top,segment,← he]
    exact (sub_le_self _ (b.bound τ hτ _ (sub_pos.mpr
      (ht.trans_lt (lt_add_of_pos_right _ hp)))).1).trans (b.bound T (hτ.trans ht) h hp).2

lemma border_int (hτ : 0 ≤ τ) (T) (hx : 0 < x) :
    IntegrableOn (fun r => west (R r) r T x) (Ioc τ T) := by
  apply (b.triangle_int hτ T hx).integral_prod_right.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact col hr _ _

lemma ae_edges (hτ : 0 ≤ τ) (ht : τ ≤ T) (hx : 0 < x) (hy : x ≤ y) :
    ∀ᵐ r ∂segment τ T, IntegrableOn (R r) (Ioc x y) ∧
    west (R r) r T x + north (R r) r T x y = west (R r) r T y + ∫ h in Ioc x y, R r h := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(b.triangle_int hτ T hx).prod_left_ae,
    (b.top_int hτ ht hx y).prod_left_ae] with r hr hi hj
  exact edges hr.2 hy (col_int hr hi) hj

lemma rectangle_int (hτ : 0 ≤ τ) (ht : τ ≤ T) (hx : 0 < x) (hy : x ≤ y) :
    Integrable (Function.uncurry R) ((segment τ T).prod (segment x y)) := by
  have hi := b.border_int hτ T hx
  have hj : Integrable (fun r => north (R r) r T x y) (segment τ T) :=
    (b.top_int hτ ht hx y).integral_prod_right
  have hk := b.border_int hτ T (hx.trans_le hy)
  apply Budget.prod_int b.source ((hi.add hj).sub hk)
  filter_upwards [b.ae_edges hτ ht hx hy] with r hr
  refine ⟨?_,hr.1,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    exact b.pos r h (hx.trans hh.1)
  · simp only [Function.uncurry,Pi.add_apply,Pi.sub_apply,segment,hr.2,add_sub_cancel_left]
    exact le_rfl

lemma balance (hτ : 0 ≤ τ) (ht : τ ≤ T) (hx : 0 < x) (hy : x ≤ y) :
    (∫ s in Ioc τ T, F s x) + (∫ h in Ioc x y, F T h) =
      (∫ s in Ioc τ T, F s y) + (∫ h in Ioc x y, F τ h) + ∫ h in Ioc x y, amount R τ T h := by
  have h₁ := b.border_int hτ T hx
  have h₂ := b.border_int hτ T (hx.trans_le hy)
  have h₃ := b.top_int hτ ht hx y
  have h₄ := b.rectangle_int hτ ht hx hy
  have h₅ : IntegrableOn (fun h => F τ (T+h-τ)) (Ioc x y) := by
    refine IntegrableOn.of_bound (by finiteness) ((b.meas τ hτ).comp
      (by fun_prop : Measurable fun h => T+h-τ)).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    have he := b.bound τ hτ (T+h-τ) (sub_pos.mpr (ht.trans_lt (lt_add_of_pos_right _ (hx.trans hh.1))))
    rw [Real.norm_eq_abs,abs_of_nonneg he.1]; exact he.2
  have he := (edges ht hy (b.west_int hτ T hx) h₅).2
  have hn : (∫ h in Ioc x y, F T h) = north (F τ) τ T x y +
      ∫ h in Ioc x y, ∫ r in Ioc τ T, top R T (h,r) := by
    rw [north,← integral_add h₅ h₃.integral_prod_left]
    refine setIntegral_congr_fun measurableSet_Ioc fun h hh => ?_
    simp only [top,segment,← (b.along τ hτ T ht h (hx.trans hh.1)).2,add_sub_cancel]
  have hm : (∫ r in Ioc τ T, west (R r) r T x) + (∫ h in Ioc x y, ∫ r in Ioc τ T, top R T (h,r)) =
      (∫ r in Ioc τ T, west (R r) r T y) + (∫ h in Ioc x y, amount R τ T h) := by
    have hh := (integral_prod _ h₃).symm.trans (integral_prod_symm _ h₃)
    have hu := (integral_prod_symm _ h₄).symm.trans (integral_prod _ h₄)
    unfold amount
    simp only [segment,Function.uncurry] at hh hu
    have hv : IntegrableOn (fun r => ∫ h in Ioc x y, R r h) (Ioc τ T) := h₄.integral_prod_left
    rw [hh,hu,← integral_add h₁ h₃.integral_prod_right,← integral_add h₂ hv]
    exact integral_congr_ae ((b.ae_edges hτ ht hx hy).mono fun _ hr => hr.2)
  rw [b.triangle_eq hτ T hx,b.triangle_eq hτ T (hx.trans_le hy),hn]
  linarith only [hm,he]

end Transport
end StableHeat.Balance
