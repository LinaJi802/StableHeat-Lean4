import StableHeat.Charge.Generator
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Two solutions on the unit interval, ordered on that whole interval. No
equation or density identity at later times is assumed. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}


structure Twin {a : ℝ} {P : Measure Ω} {ℱ : Filtration ℝ m} (N : Noise a P ℱ)
    (μ η : State) (X Y : Path Ω) (u u' : Density Ω) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  high : Segment N μ X u 1
  low : Segment N η Y u' 1
  order : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) 1, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)

def difference (μ η : State) (V : ℝ → ℝ) := eval μ V - eval η V
def capital (X Y : Path Ω) (t : ℝ) (ω : Ω) := mass (X t ω) - mass (Y t ω)

lemma nonneg (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (hV : Data V) :
    0 ≤ difference μ η V :=
  sub_nonneg.mpr (integral_mono_measure ho (ae_of_all _ hV.nn) hV.integrable)

lemma difference_integral (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (hV : BB V) :
    difference μ η V = ∫ y, V y ∂((μ : Measure ℝ) - (η : Measure ℝ)) := by
  have he := Measure.sub_add_cancel_of_le ho
  have hh : Integrable V ((μ : Measure ℝ) - (η : Measure ℝ)) := hV.integrable
  have h := integral_add_measure hh (hV.integrable (μ := (η : Measure ℝ)))
  rw [he] at h
  exact sub_eq_of_eq_add h

lemma diff_bound (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ))
    (hV : BB V) (hh : ∀ y, V y ≤ C) : difference μ η V ≤ C * (mass μ - mass η) := by
  have he : difference μ η (fun _ => (1:ℝ)) = mass μ - mass η := by simp [difference]
  rw [difference_integral ho hV,← he,difference_integral ho ⟨measurable_const,1,fun _ => by norm_num⟩,
    ← integral_const_mul]
  exact integral_mono hV.integrable (integrable_const _) (fun y => by simpa using hh y)

lemma mass_le (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) : mass η ≤ mass μ := by
  simpa only [difference,eval_one,sub_nonneg] using nonneg ho
    (V := fun _ => 1) ⟨⟨measurable_const,1,fun _ => by norm_num⟩,fun _ => zero_le_one⟩

lemma scene_of (hf : Represents μ f) (hg : Represents η g) (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) :
    Scene f g := by
  refine ⟨hf.slice,hg.slice,ae_le_of_forall_setIntegral_le hg.slice.int hf.slice.int ?_⟩
  intro s hs _
  have he {p : ℝ → ℝ} {ν : State} (hp : Represents ν p) :
      eval ν (s.indicator (fun _ => 1)) = ∫ x in s, p x := by
    rw [hp.eval,pair,← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun y => by by_cases hy : y ∈ s <;> simp [hy])
  rw [← he hg,← he hf]
  have hi : Data (s.indicator (fun _ => (1:ℝ))) :=
    ⟨⟨measurable_const.indicator hs,1,fun y => by by_cases h : y ∈ s <;> simp [h]⟩,
      fun y => indicator_nonneg (fun _ _ => zero_le_one) y⟩
  exact sub_nonneg.mp (nonneg ho hi)

namespace Twin

variable (H : Twin N μ η X Y u u')

omit [IsProbabilityMeasure P] in
lemma scene (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (ht : t ≤ 1) :
    ∀ᵐ w ∂clock P s t, Scene (u w.2 w.1) (u' w.2 w.1) := by
  filter_upwards [clock_event H.order s t,clock_time P s t,(H.high.shrink ht).slices hs,(H.low.shrink ht).slices hs]
    with w ho hw hu hv
  exact scene_of hu hv (ho _ (Icc_subset_Icc hs ht (Ioc_subset_Icc_self hw)))

omit [IsProbabilityMeasure P] in
lemma mark_order (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (ht : t ≤ 1) :
    ∀ᵐ w ∂Ito.marks P a s t, u' w.1.2 w.1.1 w.2.1 ≤ u w.1.2 w.1.1 w.2.1 := by
  have hm (v : Density Ω) (hv : Predictable ℱ v) :
      Measurable (fun w : Ito.Point Ω => v w.1.2 w.1.1 w.2.1) :=
    (uncurried hv).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le (hm u' H.low.predictable)
    (hm u H.high.predictable))).mpr ?_
  filter_upwards [H.scene hs ht] with w hw
  exact Measure.quasiMeasurePreserving_fst.ae hw.order

omit [IsProbabilityMeasure P] in
lemma capital_nn (H : Twin N μ η X Y u u') (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ᵐ[P] capital X Y t :=
  H.order.mono fun _ ho => sub_nonneg.mpr (mass_le (ho t ht))

end Twin
end StableHeat.Growth
