import StableHeat.Counting.Common

/-! The deterministic-test formulation implies adaptedness of all counts, including sets of infinite intensity. -/
noncomputable section
namespace StableHeat.Counting
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {f : Mark → ℝ} {B D : Set Mark} {A : Set Ω} {ι : Type} {n : ℕ}

def inside (s t : ℝ) (B : Set Mark) := ∀ p ∈ B, p.1 ∈ Ioc s t

lemma indicator_slab (hm : MeasurableSet B) (hf : intensity a B < ∞) (hi : inside s t B) :
    Slab a s t (B.indicator (fun _ => (1:ℝ))) := by
  refine ⟨measurable_const.indicator hm,⟨1,fun p => ?_⟩,fun p hp => ?_,?_⟩
  · by_cases h : p ∈ B <;> simp [h]
  · exact indicator_of_notMem (mt (hi p) hp) _
  exact (measure_mono (show support (B.indicator (fun _ => (1:ℝ))) ⊆ B from
    fun p hp => of_not_not fun hn => hp (indicator_of_notMem hn _))).trans_lt hf

lemma count_finite (R : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hm : MeasurableSet B) (hf : intensity a B < ∞) (hi : inside s t B) :
    ∀ᵐ ω ∂P, R.N ω B < ∞ := by
  filter_upwards [R.finite hs ht (indicator_slab hm hf hi)] with ω hw
  simpa using (integrableOn_const_iff (C := (1:ℝ))).mp
    ((integrable_indicator_iff hm).mp hw)

lemma count_adapted_fin (R : Noise a P ℱ) (ht : 0 ≤ t)
    (hm : MeasurableSet B) (hf : intensity a B < ∞) (hi : inside 0 t B) :
    Measurable[ℱ t] (fun ω => R.N ω B) := by
  let _ := R.complete
  have hx := (R.adapted le_rfl ht (indicator_slab hm hf hi)).ennreal_ofReal
  intro D hD
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hx hD) ?_
  filter_upwards [count_finite R le_rfl ht hm hf hi] with ω hw
  simp only [mem_preimage,raw,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,ENNReal.ofReal_toReal hw.ne]

lemma count_adapted (R : Noise a P ℱ) (ht : 0 ≤ t) (hm : MeasurableSet B)
    (hi : inside 0 t B) : Measurable[ℱ t] (fun ω => R.N ω B) := by
  refine @measure_limit _ (ℱ t) a R.N B fun n => ?_
  exact count_adapted_fin R ht (hm.inter (cover_patch a n).meas)
    ((measure_mono inter_subset_right).trans_lt (cover_patch a n).finite) fun p hp => hi p hp.1

lemma after_zero {X : Ω → Measure Mark}
    (hs : ∀ᵐ ω ∂P, ∀ᵐ p ∂X ω, 0 < p.1 ∧ 0 < p.2.2) :
    later 0 ∘ X =ᵐ[P] X := by
  filter_upwards [hs] with ω h
  exact Measure.restrict_eq_self_of_ae_mem (h.mono fun _ hp => hp.1)

lemma noise_meas (R : Noise a P ℱ) : Measurable R.N := by
  let _ := R.complete
  apply measurable_law a
  intro B hb
  obtain ⟨t,ht⟩ := hb.upper
  have h : Measurable[ℱ (max t 0)] (fun ω => R.N ω (B ∩ after 0)) :=
    count_adapted R (le_max_right ..) (hb.meas.inter (after_meas _)) fun p hp =>
      ⟨hp.2,(ht p hp.1).trans (le_max_left ..)⟩
  intro D hD
  apply ℱ.le (max t 0)
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (h hD) ?_
  filter_upwards [after_zero R.support] with ω he
  have hd := congrArg (fun ν : Measure Mark => ν B) he
  simp only [comp_apply,later,Measure.restrict_apply hb.meas] at hd
  simp only [mem_preimage,hd]

end StableHeat.Counting

