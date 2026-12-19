import checks.ExitProfile

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Transferring the exit cost to a fixed observation time s, allowing
an arbitrary past-measurable restriction of the mass-exit event. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

open Laplace

def fee (s t : ℝ) : ℝ := if s < t then 2*(t-s)^(-(1/4):ℝ) else 0

lemma fee_nn (s t) : 0 ≤ fee s t := by
  unfold fee
  split
  · next h => have := sub_pos.mpr h; positivity
  exact le_rfl

def dueAt (s : ℝ) (A : Set Ω) (b : (ℝ × ℝ) × Ω) : ℝ≥0∞ :=
  A.indicator (fun _ => ENNReal.ofReal (fee s b.1.1)) b.2

def assessed (X Y : Path Ω) (a h s z c : ℝ) (A : Set Ω)
    (b : (ℝ × ℝ) × Ω) : ℝ≥0∞ :=
  A.indicator (fun w => ENNReal.ofReal (2/c) *
    ENNReal.ofReal (ticket a h s z (X s w) (Y s w) b.1)) b.2

lemma due_meas (hA : MeasurableSet A) (s) : Measurable (dueAt s A) := by
  classical
  change Measurable ((Prod.snd ⁻¹' A : Set ((ℝ × ℝ) × Ω)).indicator
    (fun b => ENNReal.ofReal (fee s b.1.1)))
  refine Measurable.indicator ?_ (hA.preimage measurable_snd)
  apply Measurable.ennreal_ofReal
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
    (by fun_prop) measurable_const

omit [IsProbabilityMeasure P] in
lemma assessed_meas (H : Twin N μ η X Y u u') (hs : 0 ≤ s)
    (hA : MeasurableSet A) (h z c) :
    Measurable (assessed X Y a h s z c A) := by
  have ht : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.1) := measurable_fst.comp measurable_fst
  have he : Measurable (fun b : (ℝ × ℝ) × Ω => b.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun b : (ℝ × ℝ) × Ω => X s b.2) := ((H.high.adapted s hs).mono (ℱ.le _) le_rfl).comp
    (measurable_snd (α := ℝ × ℝ))
  have hy : Measurable (fun b : (ℝ × ℝ) × Ω => Y s b.2) := ((H.low.adapted s hs).mono (ℱ.le _) le_rfl).comp
    (measurable_snd (α := ℝ × ℝ))
  have hu : Measurable (fun b : (ℝ × ℝ) × Ω =>
      ticket a h s z (X s b.2) (Y s b.2) b.1) :=
    Measurable.ite (measurableSet_lt measurable_const ht)
      (((ht.sub measurable_const).pow_const _).mul
        (((moving H.ha hy (ht.add measurable_const) he measurable_const).sub
          (moving H.ha hx (ht.add measurable_const) he measurable_const)).div_const _))
      measurable_const
  exact (measurable_const.mul hu.ennreal_ofReal).indicator (hA.preimage measurable_snd)

lemma due_slice (q : Share H z) (hh : 0 < h) (hc : 0 < c)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s] A)
    (b : ℝ × ℝ) (hb : b ∈ rect) :
    (∫⁻ w, ENNReal.ofReal (Laplace.terminal X Y a z h (b,w) / c) * dueAt s A (b,w) ∂P) =
      ∫⁻ w, assessed X Y a h s z c A (b,w) ∂P := by
  by_cases ht : s < b.1
  case neg =>
    simp only [dueAt,assessed,fee,ticket,ite_eq_right ht,ENNReal.ofReal_zero,mul_zero]
    simp [Set.indicator]
  have h₀ : 0 ≤ b.1 := hs.trans ht.le
  let G₀ := G X Y a z h b.1 b.2
  have hf := fee_nn s b.1
  have e (r : ℝ) (hr : r ∈ Icc 0 b.1) :
      (∫⁻ w in A, ENNReal.ofReal (G₀ r w / c) ∂P) =
        ENNReal.ofReal ((∫ w in A, G₀ r w ∂P) / c) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((Laplace.int H hr.1 hr.2 hb.1.2 hh z b.2).div_const c).integrableOn
      (ae_restrict_of_ae ((bounds q hb.1.2 hh b.2).mono fun w hw =>
        div_nonneg (hw r hr).1 hc.le)),integral_div]
  let pay (r : ℝ) := ∫⁻ w in A, ENNReal.ofReal (fee s b.1) *
    ENNReal.ofReal (G₀ r w / c) ∂P
  have hm := Laplace.martingale H hs ht.le le_rfl hb.1.2 hh hA z b.2
  have he : pay b.1 = pay s := by
    unfold pay
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      e _ ⟨h₀,le_rfl⟩,e _ ⟨hs,ht.le⟩,show (∫ w in A, G₀ b.1 w ∂P) = _ from hm]
  refine Eq.trans ?_ (he.trans ?_)
  · rw [show pay b.1 = _ from (lintegral_indicator (ℱ.le _ _ hA)
      (fun w => ENNReal.ofReal (fee s b.1) * ENNReal.ofReal (G₀ b.1 w / c))).symm]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ A
    · simp only [dueAt,indicator_of_mem hw]
      exact mul_comm _ _
    simp only [dueAt,indicator_of_notMem hw,mul_zero]
  unfold pay
  rw [← lintegral_indicator (ℱ.le _ _ hA)]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ A
  · simp only [assessed,indicator_of_mem hw]
    rw [← ENNReal.ofReal_mul hf,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/c)]
    simp only [fee,ticket,ite_eq_left ht,G₀,G]
    congr 1
    ring
  simp only [assessed,indicator_of_notMem hw]

theorem due_eq (q : Share H z) (hh : 0 < h) (hc : 0 < normGap μ η a z h)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s] A) :
    (∫⁻ b, dueAt s A b ∂jointLaw P X Y μ η a z h) =
      ∫⁻ w, ∫⁻ b, assessed X Y a h s z (normGap μ η a z h) A (b,w) ∂sample ∂P := by
  have h₁ := ((terminal_meas H z h).div_const (normGap μ η a z h)).ennreal_ofReal
  have h₂ := (due_meas (ℱ.le _ _ hA) s).aemeasurable (μ := sample.prod P)
  rw [jointLaw,lintegral_withDensity_eq_lintegral_mul₀ h₁ h₂,
    lintegral_prod _ (h₁.mul h₂),← lintegral_prod_symm _
      (assessed_meas H hs (ℱ.le _ _ hA) h z (normGap μ η a z h)).aemeasurable,
    lintegral_prod _ (assessed_meas H hs (ℱ.le _ _ hA) h z (normGap μ η a z h)).aemeasurable]
  exact lintegral_congr_ae (rectangle.mono (due_slice q hh hc hs hA))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.due_meas
#print axioms StableHeat.Growth.Sampling.assessed_meas
#print axioms StableHeat.Growth.Sampling.due_eq

