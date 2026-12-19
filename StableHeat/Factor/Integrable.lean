import StableHeat.Factor.Driver

/-! Uniform pathwise variation controls the product with an integrable terminal observation or drift. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open scoped ENNReal NNReal
variable {a b c d s t r T L ε δ h x y z C D R : ℝ} {f g F G : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {B B' A A' V W : Ω × ℝ → ℝ} {U : ℝ → Ω → ℝ}


structure Variation (P : Measure Ω) (s t : ℝ) (B : Ω × ℝ → ℝ) (C : ℝ) : Prop where
  meas : Measurable B
  path : ∀ᵐ ω ∂P, IntegrableOn (fun r => B (ω,r)) (Ioc s t) ∧
    (∫ r in Ioc s t, |B (ω,r)|) ≤ C

omit [IsProbabilityMeasure P] in
lemma Variation.against (h : Variation P s t B C)
    {L : Ω → ℝ} (hi : Integrable L P) (hm : Measurable V)
    (hb : ∀ᵐ ω ∂P, ∀ r ∈ Ioc s t, |V (ω,r)| ≤ L ω) :
    Integrable (B*V) (clock P s t) := by
  have h₁ : ∀ᵐ ω ∂P, IntegrableOn (fun r => (B*V) (ω,r)) (Ioc s t) ∧
      (∫ r in Ioc s t, ‖(B*V) (ω,r)‖) ≤ C * |L ω| := by
    filter_upwards [h.path,hb] with ω hw hu
    have hj := hw.1.abs.mul_const |L ω|
    have he : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖(B*V) (ω,r)‖ ≤ |B (ω,r)| * |L ω| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left ((hu _ hr).trans (le_abs_self _)) (abs_nonneg _)
    exact ⟨hj.mono' (((h.meas.mul hm).comp
      (measurable_const.prodMk measurable_id')).aestronglyMeasurable) he,
      (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hj he).trans
        (by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _))⟩
  have h₂ := (h.meas.mul hm).norm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc s t))
  refine (integrable_prod_iff (h.meas.mul hm).aestronglyMeasurable).mpr
    ⟨h₁.mono fun _ hh => hh.1,(hi.abs.const_mul C).mono' h₂.aestronglyMeasurable ?_⟩
  filter_upwards [h₁] with ω hh
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_norm] using hh.2)

lemma Variation.int (h : Variation P s t B C) : Integrable B (clock P s t) := by
  have hi := h.against (integrable_const 1) (measurable_const (a := (1:ℝ)))
    (ae_of_all _ fun _ _ _ => (abs_one).le)
  simpa only [show (fun _ : Ω × ℝ => (1:ℝ)) = 1 from rfl,mul_one] using hi

omit [IsProbabilityMeasure P] in
lemma bounded_mul {S : Type*} [MeasurableSpace S] {M : Measure S}
    {X Y : S → ℝ} (hi : Integrable X M) (hm : Measurable Y)
    (hb : ∀ᵐ w ∂M, |Y w| ≤ C) : Integrable (Y*X) M := by
  refine (hi.norm.const_mul C).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hb] with w hw
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

lemma swapped_ae {p : Ω × ℝ → Prop} (h : ∀ᵐ w ∂clock P s t, p w) :
    ∀ᵐ r ∂volume.restrict (Ioc s t), ∀ᵐ ω ∂P, p (ω,r) := by
  apply Measure.ae_ae_of_ae_prod (p := fun w : ℝ × Ω => p (w.2,w.1))
  exact (Measure.measurePreserving_swap (μ := volume.restrict (Ioc s t))
    (ν := P)).quasiMeasurePreserving.ae h

namespace Driver

lemma cur_bound (h : Driver P ℱ s t U V W) :
    ∃ C, ∀ᵐ w ∂clock P s t, |V w| ≤ C := by
  obtain ⟨C,_,hc⟩ := h.bound
  refine ⟨C,?_⟩
  have hn : Measurable (fun w => |V w|) := by simpa only [Real.norm_eq_abs] using h.current.norm
  have hs : ∀ᵐ w ∂(volume.restrict (Ioc s t)).prod P, |V (w.2,w.1)| ≤ C := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le (hn.comp measurable_swap)
      measurable_const)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,swapped_ae h.rep] with r hr he
    filter_upwards [he,hc r (Ioc_subset_Icc_self hr)] with ω hw hb
    change |V (ω,r)| ≤ C
    rw [hw]; exact hb
  exact (Measure.measurePreserving_swap (μ := P) (ν := volume.restrict (Ioc s t))).quasiMeasurePreserving.ae hs

lemma integrable (h : Driver P ℱ s t U V W) (hv : Variation P s t B C) :
    Integrable (B*corrected U W t) (clock P s t) ∧ Integrable (B*V) (clock P s t) := by
  obtain ⟨D,hd⟩ := h.cur_bound
  have hh : Integrable (fun ω => ∫ v in Ioc s t, |W (ω,v)|) P :=
    h.int.abs.integral_prod_left
  rw [mul_comm B V]
  refine ⟨hv.against ((h.endpoint ⟨h.le,le_rfl⟩).abs.add hh) h.measurable ?_,
    bounded_mul hv.int h.current hd⟩
  filter_upwards [h.int.prod_right_ae] with ω hw r hr
  refine (abs_sub _ _).trans (add_le_add le_rfl (abs_integral_le_integral_abs.trans ?_))
  exact setIntegral_mono_set hw.abs (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ hv => Ioc_subset_Ioc_left hr.1.le hv)

end Driver
end StableHeat.Growth
