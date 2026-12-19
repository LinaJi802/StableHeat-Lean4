import checks.GapSampling

/-! Actual probability measures for (4.5). The disintegration is stated for
every measurable set, and the density at time s is tested against every
event of the original filtration at that time. -/
noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 


def fiber (P : Measure Ω) (X Y : Path Ω) (μ η : State) (a z h t x : ℝ) :=
  P.withDensity fun w => ENNReal.ofReal (G X Y a z h t x t w / start μ η a z h t x)

lemma fiber_event (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (he : 0 < start μ η a z h t x) (hs : s ∈ Icc 0 t) (hA : MeasurableSet[ℱ s] A) :
    fiber P X Y μ η a z h t x A =
      ENNReal.ofReal ((∫ w in A, G X Y a z h t x s w ∂P)/start μ η a z h t x) := by
  have hb : ∀ᵐ w ∂P, 0 ≤ G X Y a z h t x t w / start μ η a z h t x :=
    (bounds q ht.2 hh x).mono fun _ hw => div_nonneg (hw t ⟨ht.1,le_rfl⟩).1 he.le
  rw [fiber,withDensity_apply _ (ℱ.le _ _ hA),← ofReal_integral_eq_lintegral_ofReal
    ((int H ht.1 le_rfl ht.2 hh z x).div_const _).integrableOn (ae_restrict_of_ae hb),
    integral_div,martingale H hs.1 hs.2 le_rfl ht.2 hh hA]

lemma fiber_prob (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (he : 0 < start μ η a z h t x) : IsProbabilityMeasure (fiber P X Y μ η a z h t x) := by
  constructor
  rw [fiber_event q ht hh he (right_mem_Icc.mpr ht.1) MeasurableSet.univ,
    Measure.restrict_univ,mean H ht.1 le_rfl ht.2 hh,div_self he.ne',ENNReal.ofReal_one]

theorem fiber_past (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (he : 0 < start μ η a z h t x) (hs : s ∈ Icc 0 t) (hA : MeasurableSet[ℱ s] A) :
    (fiber P X Y μ η a z h t x).real A =
      ∫ w in A, G X Y a z h t x s w / start μ η a z h t x ∂P := by
  rw [integral_div,measureReal_def,fiber_event q ht hh he hs hA,ENNReal.toReal_ofReal]
  exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae
    ((bounds q ht.2 hh x).mono fun _ hw => (hw s hs).1))) he.le

lemma uniform (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    0 < normGap μ η a z h ∧ ∀ b ∈ rect, 0 < initial μ η a z h b := by
  have hp := floor_pos H.ha hd R
  exact ⟨hp.trans_le (normalize q hd hz hy hm hh).2.1,
    fun b hb => hp.trans_le (start_bounds q hd hz hy hm hh hb.1 hb.2).1⟩

theorem disintegrate (H : Twin N μ η X Y u u') (hc : 0 < normGap μ η a z h)
    (hb : ∀ b ∈ rect, 0 < initial μ η a z h b)
    {E : Set ((ℝ × ℝ) × Ω)} (hE : MeasurableSet E) :
    jointLaw P X Y μ η a z h E =
      ∫⁻ b, ENNReal.ofReal (initial μ η a z h b / normGap μ η a z h) *
        fiber P X Y μ η a z h b.1 b.2 {w | (b,w) ∈ E} ∂sample := by
  have hF := (((terminal_meas H z h).div_const (normGap μ η a z h)).ennreal_ofReal).indicator hE
  rw [jointLaw,withDensity_apply _ hE,← lintegral_indicator hE,lintegral_prod _ hF]
  refine lintegral_congr_ae (rectangle.mono fun b hq => ?_)
  let A := {w | (b,w) ∈ E}
  have hA : MeasurableSet A := hE.preimage (measurable_const.prodMk measurable_id')
  let u := initial μ η a z h b
  have h₀ : 0 < u := hb b hq
  dsimp only
  rw [fiber,withDensity_apply _ hA,← lintegral_indicator hA,← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  by_cases hw : (b,w) ∈ E
  · rw [indicator_of_mem hw,indicator_of_mem (show w ∈ A from hw),
      ← ENNReal.ofReal_mul (div_nonneg h₀.le hc.le)]
    change ENNReal.ofReal (G X Y a z h b.1 b.2 b.1 w / _) =
      ENNReal.ofReal (u/_ * (G X Y a z h b.1 b.2 b.1 w / u))
    congr 1
    field_simp
  · rw [indicator_of_notMem hw,indicator_of_notMem (show w ∉ A from hw),mul_zero]

theorem probability (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    IsProbabilityMeasure (jointLaw P X Y μ η a z h) := by
  obtain ⟨hc,hb⟩ := uniform q hd hz hy hm hh
  constructor
  rw [disintegrate H hc hb MeasurableSet.univ]
  refine (lintegral_congr_ae (g := fun b => ENNReal.ofReal
    (initial μ η a z h b / normGap μ η a z h)) ?_).trans ?_
  · filter_upwards [rectangle] with b hq
    have ht : b.1 ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hq.1.1,hq.1.2⟩
    have hp := fiber_prob q ht hh.1 (x := b.2) (hb b hq)
    rw [show {w : Ω | (b,w) ∈ (univ : Set ((ℝ × ℝ) × Ω))} = univ by simp, hp.measure_univ,
      mul_one]
  · rw [← ofReal_integral_eq_lintegral_ofReal ((normalize q hd hz hy hm hh).1.div_const _)
      (rectangle.mono fun b hq => div_nonneg (hb _ hq).le hc.le),integral_div]
    exact (congrArg ENNReal.ofReal (div_self hc.ne')).trans ENNReal.ofReal_one

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.probability
#print axioms StableHeat.Growth.Laplace.fiber_past
#print axioms StableHeat.Growth.Laplace.disintegrate

