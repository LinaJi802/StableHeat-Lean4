import checks.GapLaw

noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson SPDE.Dynkin
variable {a x z h R D : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
    {H : Twin N μ η X Y u u'}
local notation "g₀" => initial μ η a z h
local notation "g₁" => terminal X Y a z h
local notation "C₀" => normGap μ η a z h
local notation "Q₀" => jointLaw P X Y μ η a z h

omit [IsProbabilityMeasure P] in
lemma terminal_range (q : Share H z) (hh : 0 < h) :
    ∀ᵐ p ∂sample.prod P, g₁ p ∈ Icc 0 (1/z) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae rectangle,
    Measure.quasiMeasurePreserving_snd.ae H.order] with p hp hw
  have ht : p.1.1 ∈ Icc (0:ℝ) 1 := ⟨le_trans (by norm_num) hp.1.1,hp.1.2⟩
  have hr := lt_add_of_pos_right p.1.1 hh
  have hv : Data (cone a (p.1.1+h) p.1.2 p.1.1) := infinite_data H.ha (sub_pos.mpr hr) _
  refine ⟨(score_bounds H.ha q.positive hr (hw _ ht) p.1.2).1,?_⟩
  apply div_le_div_of_nonneg_right _ q.positive.le
  exact (sub_le_self _ (exp_pos _).le).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn _ hv.nn)))

/-- (4.5) in real-valued integral form for every measurable event.
The constants are independent of the gap, scale, pair, and probability space. -/
theorem gap_sampling (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    0 < floorGap a R D ∧ C₀ ∈ Icc (floorGap a R D) (hi a D) ∧
    C₀ = (∫ b in rect, g₀ b ∂volume.prod volume) ∧
    IsProbabilityMeasure Q₀ ∧ Integrable g₁ (sample.prod P) ∧
    (∀ E, MeasurableSet E → (Q₀).real E =
      (∫ p in E, g₁ p ∂((volume.prod volume).restrict rect).prod P) / C₀) := by
  have hp := floor_pos H.ha hd R
  have hu := normalize q hd hz hy hm hh
  have hc := hp.trans_le hu.2.1
  have hn := terminal_range q hh.1
  have hi₀ := Integrable.of_bound (terminal_meas H z h).aestronglyMeasurable (1/z)
    (hn.mono fun p h => (Real.norm_of_nonneg h.1).le.trans h.2)
  refine ⟨hp,hu.2,by rw [normGap,exact_rectangle],probability q hd hz hy hm hh,hi₀,?_⟩
  intro E hE
  have hi₁ : IntegrableOn (fun p => g₁ p / C₀) E (sample.prod P) :=
    (hi₀.div_const _).integrableOn
  have hn₁ : ∀ᵐ p ∂(sample.prod P).restrict E, 0 ≤ g₁ p / C₀ :=
    ae_restrict_of_ae (hn.mono fun _ h => div_nonneg h.1 hc.le)
  rw [← exact_rectangle,measureReal_def,jointLaw,withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal hi₁ hn₁,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn₁),
    integral_div]

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.terminal_range
#print axioms StableHeat.Growth.Laplace.gap_sampling

