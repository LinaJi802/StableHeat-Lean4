import StableHeat.Integrals.Converge

/-! Predictable approximation under a pathwise integrability condition. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {F : Field Ω} {N : Noise a P ℱ} {Z U : ℕ → Ω → ℝ} {D : ℕ → Field Ω}

def restrictCost (F : Field Ω) (a s t : ℝ) (n : ℕ) :=
  withinBox (fun w p => if |F w p| ≤ (n:ℝ) then F w p else 0) (window a s t n)

lemma Known.restrictCost (h : Known ℱ F) (a s t : ℝ) (n : ℕ) :
    Known ℱ (Poisson.restrictCost F a s t n) := by
  refine Known.withinBox ?_ (window_box a s t n).measurable
  let _ := predict ℱ
  have hh : Measurable (uncurry F) := h
  exact Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hh) measurable_const) hh measurable_const

omit m in
lemma restrictCost_bound (F : Field Ω) (a s t : ℝ) (n : ℕ) (w p) :
    |restrictCost F a s t n w p| ≤ (n:ℝ) ∧
    toll (restrictCost F a s t n w p) ≤ toll (F w p) := by
  have hz : toll 0 = 0 := by simp [toll]
  by_cases hp : p ∈ window a s t n
  · by_cases h : |F w p| ≤ (n:ℝ)
    · simp [restrictCost,withinBox,uncurry,h,hp]
    · simp [restrictCost,withinBox,uncurry,h,hp,hz,toll_nn]
  · simp [restrictCost,withinBox,hp,hz,toll_nn]

omit m in
lemma restrictCost_support (F : Field Ω) (a s t : ℝ) (n : ℕ) (w p) (hp : p.1 ∉ Ioc s t) :
    restrictCost F a s t n w p = 0 :=
  by
    have hu : p ∉ window a s t n := fun h => hp ((window_box _ _ _ _).time _ h)
    simp [restrictCost,withinBox,hu]

omit m in
lemma restrictCost_limit (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) (a) (w p) :
    Tendsto (fun n => restrictCost F a s t n w p) atTop (𝓝 (F w p)) := by
  apply tendsto_const_nhds.congr'
  by_cases hp : p.1 ∈ Ioc s t
  · filter_upwards [eventually_mem_spanningSets (intensity a) p,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |F w p|)] with n hn hn'
    have he : p ∈ window a s t n := ⟨hn,hp⟩
    simp [restrictCost,withinBox,uncurry,he,show |F w p| ≤ (n:ℝ) from hn']
  · exact Eventually.of_forall fun n =>
      (hu _ _ hp).trans (restrictCost_support _ _ _ _ n _ _ hp).symm

lemma restrictCost_charge (h : Known ℱ F) (hf : FiniteAction P a F)
    (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) :
    ∀ᵐ w ∂P, Tendsto (fun n => charge a (restrictCost F a s t n) F w) atTop (𝓝 0) := by
  filter_upwards [hf.finite] with w hw
  have hc := toll_convergence (u := fun n => restrictCost F a s t n w) (f := F w)
    (fun n => (h.restrictCost a s t n).meas.comp measurable_prodMk_left) hw
    (fun n => ae_of_all _ fun p => (restrictCost_bound _ _ _ _ _ _ _).2)
    (ae_of_all _ (restrictCost_limit hu a w)) (hf.at_mark w) hw
  simpa only [charge,sub_self,toll,abs_zero,κ_zero,integral_zero] using hc

variable [IsProbabilityMeasure P]

lemma restrictCost_int (h : Known ℱ F) (a s t : ℝ) (n : ℕ) :
    Integrable (uncurry (restrictCost F a s t n)) (P.prod (intensity a)) := by
  let A := (univ ×ˢ window a s t n : Set (Ω × Mark))
  have ha : MeasurableSet A := MeasurableSet.univ.prod (window_box _ _ _ _).measurable
  have hv : (P.prod (intensity a)) A < ⊤ := by
    rw [show A = _ ×ˢ _ from rfl,Measure.prod_prod,measure_univ,one_mul]
    exact (window_box _ _ _ _).finite
  have hi : IntegrableOn (uncurry (restrictCost F a s t n)) A (P.prod (intensity a)) :=
    IntegrableOn.of_bound hv (h.restrictCost a s t n).meas.aestronglyMeasurable n
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs]
        exact (restrictCost_bound _ _ _ _ _ _ _).1)
  apply (hi.integrable_indicator ha).congr
  refine ae_of_all _ fun q => ?_
  by_cases hq : q.2 ∈ window a s t n <;> simp [A,uncurry,restrictCost,withinBox,hq]

theorem Known.local_approximation (h : Known ℱ F) (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : FiniteAction P a F) (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) :
    ∃ D : ℕ → Field Ω, (∀ n, Plan a ℱ t s (D n)) ∧
      ∀ᵐ w ∂P, Tendsto (fun n => charge a (D n) F w) atTop (𝓝 0) := by
  let H := Poisson.restrictCost F a s t
  have hi n := toll_int (restrictCost_int (P := P) h a s t n)
  choose ε he hb using fun n => small_real (dime_pos n)
  choose G hg hx using fun n => (h.restrictCost a s t n).modular hs ht (hi n)
    (restrictCost_support F a s t n) (he n)
  have hm n : Measurable (charge a (H n) (G n)) :=
    charge_meas _ (h.restrictCost a s t n).meas (hg n).measurable
  obtain ⟨_,_,he'⟩ := series (μ := P) hm (fun _ _ => charge_nn _ _ _ _)
    (fun n => (charge_budget (hx n)).cap.trans (hb n))
  have hv n : FiniteAction P a (H n) :=
    ⟨(h.restrictCost a s t n).meas,(hi n).prod_right_ae⟩
  have hg' n : FiniteAction P a (G n) :=
    ⟨(hg n).measurable,(toll_int ((hg n).int P)).prod_right_ae⟩
  refine ⟨G,hg,?_⟩
  filter_upwards [he',restrictCost_charge h hf hu,ae_all_iff.mpr fun n =>
    charge_tri (hg' n) (hv n) hf] with w h₁ h₂ hw
  have hc := (h₁.2.add h₂).const_mul 4
  rw [add_zero,mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => charge_nn _ _ _ _) (fun n => ?_)
  rw [charge_flip a (H n) (G n)]
  exact hw n

end StableHeat.Poisson
