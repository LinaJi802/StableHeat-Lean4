import StableHeat.Balance.Shift

/-! Transport over the part of a heat characteristic inside a time
interval. The nonnegative source is integrated using its balance against
the given bounded endpoint values. -/
noncomputable section
namespace StableHeat.Balance
open Real Set Filter Topology MeasureTheory
variable {F R : ℝ → ℝ → ℝ} {C τ T x y s r : ℝ}

structure Transport (F R : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  bound : ∀ s ≥ 0, ∀ h > 0, F s h ∈ Icc 0 C
  meas : ∀ s ≥ 0, Measurable (F s)
  source : Measurable (Function.uncurry R)
  pos : ∀ r, ∀ h > 0, 0 ≤ R r h
  along : ∀ s ≥ 0, ∀ t ≥ s, ∀ h > 0,
    IntegrableOn (fun r => R r (t+h-r)) (Ioc s t) ∧
    F t h - F s (t+h-s) = ∫ r in Ioc s t, R r (t+h-r)

abbrev segment (x y : ℝ) := (volume : Measure ℝ).restrict (Ioc x y)
def triangle (R : ℝ → ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) :=
  if p.2 ≤ p.1 then R p.2 (p.1+x-p.2) else 0

lemma row (hs : s ∈ Ioc τ T) (R x) :
    (∫ r in Ioc τ T, triangle R x (s,r)) = ∫ r in Ioc τ s, R r (s+x-r) := by
  have he : (fun r => triangle R x (s,r)) = (Iic s).indicator (fun r => R r (s+x-r)) := by
    ext; simp [triangle,indicator,mem_Iic]
  rw [he,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,min_eq_right hs.2]

lemma col (hr : r ∈ Ioc τ T) (R x) :
    (∫ s in Ioc τ T, triangle R x (s,r)) = west (R r) r T x := by
  have he : (fun s => triangle R x (s,r)) = (Ici r).indicator (fun s => R r (s+x-r)) := by
    ext; simp [triangle,indicator,mem_Ici]
  have ha : Ioc τ T ∩ Ici r = Icc r T := by
    ext s; simp only [mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]; constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨hr.1.trans_le h.1,h.2⟩,h.1⟩
  rw [he,setIntegral_indicator measurableSet_Ici,ha,integral_Icc_eq_integral_Ioc]; rfl

lemma col_int (hr : r ∈ Ioc τ T)
    (hi : IntegrableOn (fun s => triangle R x (s,r)) (Ioc τ T)) :
    IntegrableOn (fun s => R r (s+x-r)) (Ioc r T) := by
  apply (hi.mono_set (Ioc_subset_Ioc_left hr.1.le)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ite_eq_left hs.1.le

namespace Transport
variable (b : Transport F R C)
include b

lemma row_budget (hτ : 0 ≤ τ) (hx : 0 < x) (hs : s ∈ Ioc τ T) :
    Budget (segment τ T) (fun r => triangle R x (s,r)) C := by
  obtain ⟨hi,he⟩ := b.along τ hτ s hs.1.le x hx
  refine ⟨ae_of_all _ fun r => ?_,?_,?_⟩
  · simp only [triangle,Pi.zero_apply]
    split
    next h => exact b.pos _ _ (sub_pos.mpr (h.trans_lt (lt_add_of_pos_right _ hx)))
    next => exact le_rfl
  · have hm : (fun r => triangle R x (s,r)) = (Iic s).indicator (fun r => R r (s+x-r)) := by
      ext; simp [triangle,indicator,mem_Iic]
    rw [hm,segment,← IntegrableOn,integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
      inter_comm,Ioc_inter_Iic,min_eq_right hs.2]
    exact hi
  · rw [segment,row hs,← he]
    exact (sub_le_self _ (b.bound τ hτ _ (sub_pos.mpr
      (hs.1.trans (lt_add_of_pos_right _ hx)))).1).trans (b.bound s (hτ.trans hs.1.le) x hx).2

lemma triangle_int (hτ : 0 ≤ τ) (T) (hx : 0 < x) :
    Integrable (triangle R x) ((segment τ T).prod (segment τ T)) := by
  have hm : Measurable (triangle R x) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (b.source.comp (measurable_snd.prodMk ((measurable_fst.add_const x).sub measurable_snd)))
      measurable_const
  exact Budget.prod_int hm (integrable_const C)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => b.row_budget hτ hx hs)

lemma west_int (hτ : 0 ≤ τ) (T) (hx : 0 < x) :
    IntegrableOn (fun r => F τ (r+x-τ)) (Ioc τ T) := by
  refine IntegrableOn.of_bound (by finiteness)
    ((b.meas τ hτ).comp (by fun_prop : Measurable fun r => r+x-τ)).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h := b.bound τ hτ (r+x-τ) (sub_pos.mpr (hr.1.trans (lt_add_of_pos_right _ hx)))
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2

lemma triangle_eq (hτ : 0 ≤ τ) (T) (hx : 0 < x) :
    (∫ s in Ioc τ T, F s x) = west (F τ) τ T x +
      ∫ r in Ioc τ T, west (R r) r T x := by
  have hi := b.triangle_int hτ T hx
  have hk : (∫ r in Ioc τ T, west (R r) r T x) = ∫ p, triangle R x p ∂(segment τ T).prod (segment τ T) := by
    rw [integral_prod_symm _ hi]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => (col hr R x).symm
  rw [hk,integral_prod _ hi,west,← integral_add (b.west_int hτ T hx) hi.integral_prod_left]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [segment,row hs,← (b.along τ hτ s hs.1.le x hx).2,add_sub_cancel]

end Transport
end StableHeat.Balance
