import StableHeat.WeakLp.Interval
import StableHeat.Bridge.Root

/-! The predictable power integral B_T and the exact Lévy scaling.
No condition on H at the single time zero is used in the estimate. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
open SPDE
variable {H : Density Ω} {I : ℝ → Ω → ℝ}

def inputPower (P : Measure Ω) (a T : ℝ) (H : Density Ω) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ t in Ioc (0:ℝ) T, ∫⁻ x, ENNReal.ofReal (|H t w x| ^ a) ∂volume ∂volume ∂P

def linearField (H : Density Ω) : Field Ω :=
  fun w p => H p.1 w p.2.1 * p.2.2

lemma linearField_known (h : Predictable ℱ H) : Known ℱ (linearField H) := by
  let _ := predict ℱ
  exact (predict_field h).mul (predict_mark ℱ).snd.snd

lemma linear_cost (ha : a ∈ Ioo (1:ℝ) 2) (h : Predictable ℱ H)
    (hi : inputPower P a T H < ∞) (hc : 0 ≤ c) :
    Budget (P.prod (intensity a))
      (fun q => toll (c*segmentField (linearField H) 0 T q.1 q.2))
      (c^a * (inputPower P a T H).toReal) := by
  let G := fun q : Ω × Mark => ENNReal.ofReal (toll (c*segmentField (linearField H) 0 T q.1 q.2))
  have hm := toll_cont.measurable.comp (measurable_const (a := c) |>.mul
    (((linearField_known h).segment 0 T).meas))
  have hG : Measurable G := hm.ennreal_ofReal
  refine Budget.of_cap hm (ae_of_all _ fun _ => toll_nn _) (by positivity) ?_
  rw [lintegral_prod _ hG.aemeasurable,ENNReal.ofReal_mul (rpow_nonneg hc _),
    ENNReal.ofReal_toReal hi.ne,inputPower,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  have hw : Measurable (fun p => G (w,p)) := hG.comp measurable_prodMk_left
  rw [intensity,lintegral_prod _ hw.aemeasurable,
    ← Measure.restrict_restrict_of_subset (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ ht => ht.1),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ Ioc 0 T
  · have htx : Measurable (fun y : ℝ × ℝ => G (w,t,y)) := hw.comp (measurable_const.prodMk measurable_id')
    rw [indicator_of_mem ht,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod _ htx.aemeasurable]
    refine lintegral_mono fun x => ?_
    have he := (Joint.toll_linear ha (c*H t w x)).cap
    rw [abs_mul,abs_of_nonneg hc,mul_rpow hc (abs_nonneg _),ENNReal.ofReal_mul
      (rpow_nonneg hc _)] at he
    simpa only [G,segmentField,ite_eq_left ht,linearField,mul_assoc] using he
  simp only [G,segmentField,ite_eq_right ht,mul_zero,toll,abs_zero,κ_zero,
    ENNReal.ofReal_zero,lintegral_zero,zero_le]

def Controlled (P : Measure Ω) (a T : ℝ) (F : Field Ω) (H : Density Ω) : Prop :=
  ∀ᵐ q ∂P.prod (intensity a), q.2.1 ∈ Ioc 0 T →
    |F q.1 q.2| ≤ |linearField H q.1 q.2|

lemma scaled_cost (ha : a ∈ Ioo (1:ℝ) 2) (h : Predictable ℱ H)
    (hi : inputPower P a T H < ∞) (hf : Known ℱ F)
    (hb : Controlled P a T F H) (hc : 0 ≤ c) :
    Budget (P.prod (intensity a))
      (fun q => toll (c*segmentField F 0 T q.1 q.2))
      (c^a * (inputPower P a T H).toReal) := by
  have hm := toll_cont.measurable.comp (measurable_const (a := c) |>.mul ((hf.segment 0 T).meas))
  refine (linear_cost ha h hi hc).mono hm (ae_of_all _ fun _ => toll_nn _) ?_
  filter_upwards [hb] with q hq
  apply κ_mono (abs_nonneg _)
  simp only [abs_mul,segmentField]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split
  · exact hq (by assumption)
  exact le_rfl

lemma finite_cost (ha : a ∈ Ioo (1:ℝ) 2) (h : Predictable ℱ H)
    (hi : inputPower P a T H < ∞) (hf : Known ℱ F)
    (hb : Controlled P a T F H) :
    FiniteCost P a ℱ (segmentField F 0 T) := by
  refine ⟨hf.segment 0 T,?_⟩
  simpa only [one_mul] using! (scaled_cost ha h hi hf hb zero_le_one).int

end StableHeat.Poisson
