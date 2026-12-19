import checks.ExitPrice

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Bound the joint-law price of observing a crossing at s by the
mass-biased probability of its past-measurable event, uniformly in s. -/
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}

open Laplace

theorem due_bound (q : Share H z) (hp : p a < 10/9) (hc : Envelope a C)
    (hh : 0 < h) (hn : 0 < normGap μ η a z h)
    (hs : s ∈ Icc (0:ℝ) 1) (hA : MeasurableSet[ℱ s] A) :
    (∫⁻ b, dueAt s A b ∂jointLaw P X Y μ η a z h) ≤
    ENNReal.ofReal (80*C/normGap μ η a z h * (shifted P X Y z).real A) := by
  let c := normGap μ η a z h
  have hz := q.positive
  have hC := hc.1
  have hc' : 0 < c := hn
  have hB := ℱ.le _ _ hA
  let f := fun w => 80*C/c * (capital X Y s w/z)
  have hf : Integrable f P := ((H.cap_int hs).div_const _).const_mul _
  have hf' : ∀ᵐ w ∂P, 0 ≤ f w := (H.capital_nn hs).mono fun w hw =>
    mul_nonneg (by positivity) (div_nonneg hw hz.le)
  rw [due_eq q hh hn hs.1 hA]
  trans ∫⁻ w, A.indicator (fun w => ENNReal.ofReal (f w)) w ∂P
  · refine lintegral_mono_ae (H.order.mono fun w hw => ?_)
    by_cases ha : w ∈ A
    · simp only [assessed,indicator_of_mem ha]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hx := (exit_profile H.ha hp hc hh hz hs.1 (hw _ hs)).cap
      refine (mul_le_mul_right hx _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / normGap μ η a z h)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      unfold f capital c
      ring
    simp only [assessed,indicator_of_notMem ha,lintegral_zero,le_refl]
  rw [lintegral_indicator hB,← ofReal_integral_eq_lintegral_ofReal hf.integrableOn
    (ae_restrict_of_ae hf'),q.event hs hA]
  unfold f c
  rw [integral_const_mul,integral_div]

def tested (s : ℝ) (A : Set Ω) := {b : (ℝ × ℝ) × Ω | s < b.1.1 ∧ b.2 ∈ A}

lemma tested_meas (s : ℝ) (hA : MeasurableSet A) : MeasurableSet (tested s A) :=
  (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
    (hA.preimage measurable_snd)

theorem tested_bound (q : Share H z) (hp : p a < 10/9) (hc : Envelope a C)
    (hh : 0 < h) (hn : 0 < normGap μ η a z h)
    (hs : s ∈ Icc (0:ℝ) 1) (hA : MeasurableSet[ℱ s] A)
    {F : (ℝ × ℝ) × Ω → ℝ≥0∞}
    (hf : ∀ᵐ b ∂jointLaw P X Y μ η a z h, b ∈ tested s A →
      F b ≤ ENNReal.ofReal (fee s b.1.1)) :
    ((jointLaw P X Y μ η a z h).withDensity F).real (tested s A) ≤
      80*C/normGap μ η a z h * (shifted P X Y z).real A := by
  have he := tested_meas s (ℱ.le _ _ hA)
  rw [measureReal_def,withDensity_apply _ he,← lintegral_indicator he]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (le_trans ?_ (due_bound q hp hc hh hn hs hA)))
    (ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (mul_nonneg
      (by norm_num) hc.1.le) hn.le) measureReal_nonneg)).le
  apply lintegral_mono_ae
  filter_upwards [hf] with b hb
  by_cases hm : b ∈ tested s A
  · rw [indicator_of_mem hm,dueAt,indicator_of_mem hm.2]
    exact hb hm
  rw [indicator_of_notMem hm]
  exact bot_le

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.due_bound
#print axioms StableHeat.Growth.Sampling.tested_bound

