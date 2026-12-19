import StableHeat.Recode.Split

/-! Every event in the canonical past is read from the past restriction of the random measure, up to a null set. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}
open Cloud (World base flow noise bins mbins)
variable [IsProbabilityMeasure P]

lemma past_readout (ht : 0 ≤ t) {S : Set World} (hS : MeasurableSet[flow a t] S) :
    ∃ V : Set (Measure Mark), MeasurableSet V ∧
      ∀ᵐ w ∂base a, w ∈ S ↔ early t (Cloud.N w) ∈ V := by
  let R := toRain (noise a)
  let Y := S.indicator fun _ => (1:ℝ)
  have hY : Measurable[flow a t] Y := measurable_const.indicator hS
  have hi (w) : Y w = 1 ↔ w ∈ S := by by_cases h : w ∈ S <;> simp [Y,h]
  have hm : Measurable Y := hY.mono ((flow a).le t) le_rfl
  let X (w : Aug (base a)) := (early t (R.N w),Y (forget (base a) w))
  have hx : Measurable[augment (base a) (flow a) t] X :=
    (R.early_meas ht).prodMk (hY.comp (augment_adapted _ _ _))
  let p (z : Measure Mark × ℝ) (ν : Measure Mark) := z.2 = Y (bins a (z.1 + ν))
  have hp : MeasurableSet {z : (Measure Mark × ℝ) × Measure Mark | p z.1 z.2} :=
    measurableSet_eq_fun measurable_fst.snd (hm.comp ((mbins a).comp
      (maddMeasures.comp (measurable_fst.fst.prodMk measurable_snd))))
  have h : ∀ᵐ w ∂(base a).completion, p (X w) (later t (R.N w)) := by
    filter_upwards [R.split t,(completion_preserves _).quasiMeasurePreserving.ae (decode a)]
      with w hw hw'
    change Y (forget (base a) w) = Y (bins a (early t (R.N w) + later t (R.N w)))
    rw [hw]
    exact congrArg Y hw'.symm
  obtain ⟨ν,he⟩ := R.freeze ht hx hp h
  let F (m : Measure Mark) := bins a (m+ν)
  have hf : Measurable F := (mbins _).comp (maddMeasures.comp
    (measurable_id'.prodMk measurable_const))
  refine ⟨F ⁻¹' S,hf ((flow a).le _ _ hS),?_⟩
  have he' : ∀ᵐ w ∂base a, Y w = Y (F (early t (Cloud.N w))) := he
  filter_upwards [he'] with w hw
  rw [← hi,hw,hi]; rfl

namespace Rain
variable (R : Rain a P ℱ)

lemma config_adapted (t) : Measurable[ℱ t,flow a t] R.config := by
  intro S hS
  let r := max t 0
  have hr : 0 ≤ r := le_max_right _ _
  obtain ⟨V,hV,h⟩ := past_readout hr ((flow a).mono (le_max_left t 0) _ hS)
  have hm : Measurable[ℱ t] (early r ∘ R.N) := by
    rcases le_total 0 t with ht|ht
    · simpa only [r,max_eq_left ht] using R.early_meas ht
    · have e : early r ∘ R.N = fun _ => 0 := funext fun _ => by
        unfold r; rw [max_eq_right ht]; exact early_zero _
      rw [e]; exact measurable_const
  let _ := R.complete
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm hV)
  filter_upwards [R.config_law.quasiMeasurePreserving.ae h,R.reads] with w hw he
  change R.config w ∈ S ↔ early r (R.N w) ∈ V
  exact hw.trans (by rw [show Cloud.N (R.config w) = R.N w from he])

lemma sample_adapted (t) : Measurable[ℱ t,augment (base a) (flow a) t] R.sample := by
  intro S hS
  obtain ⟨V,hV,h⟩ := augment_event _ _ hS
  let _ := R.complete
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (R.config_adapted t hV) (R.sample_law.quasiMeasurePreserving.ae h)

end Rain

end StableHeat.Counting

