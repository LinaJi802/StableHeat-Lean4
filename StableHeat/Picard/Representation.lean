import StableHeat.Picard.Cadlag

/-! The density just before a mark represents the state off its jump times. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

lemma first_density (a d μ) (ht : 0 < t) {A} (hA : MeasurableSet A) :
    first a d μ t A = ∫⁻ x in A, seed a d μ t x := by
  simp only [first,seed,ite_eq_left ht,diffuse,smul_apply,smul_eq_mul,
    withDensity_apply _ hA,lintegral_const_mul _ (mheat μ measurable_const measurable_id')]

lemma response_density (a d μ ω) (hp : 0 < p.1 ∧ p.1 < t) {A} (hA : MeasurableSet A) :
    response a d μ t ω p A = ∫⁻ x in A, carry a d t x p * bill a d μ ω p := by
  simp only [response,ite_eq_left (show p.1 ∈ Ioc 0 t from ⟨hp.1,hp.2.le⟩),diffuse,
    ite_eq_left (sub_pos.mpr hp.2),smul_apply,smul_eq_mul,withDensity_apply _ hA,
    lintegral_mul_const _ (mcarry a d measurable_const measurable_id' measurable_const)]
  simp only [carry,ite_eq_left hp,heat,M_atom]
  rw [lintegral_const_mul' _ _ (show survival a d (t-p.1) ≠ ∞ from ENNReal.ofReal_ne_top)]
  ac_rfl

lemma Good.represents (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (ht : 0 < t)
    (he : N ω (level t) = 0) :
    (state a d μ t ω : Measure ℝ) =
      volume.withDensity (fun x => ENNReal.ofReal (density a d μ t ω x)) := by
  have hm (p : Mark) : Measurable fun x => carry a d t x p * bill a d μ ω p :=
    (mcarry a d measurable_const measurable_id' measurable_const).mul measurable_const
  ext A hA
  rw [h.raw ha hd,h.raw_sum ha hd (le_refl t),FiniteMeasure.toMeasure_add,coe_sum,add_apply,
    sum_apply,withDensity_apply _ hA]
  simp_rw [density, ENNReal.ofReal_toReal (h.finite_limit ha hd _ _),h.propagated ha (le_refl t)]
  rw [lintegral_add_left (mseed a d μ measurable_const measurable_id'),
    lintegral_finsetSum _ (fun p _ => hm p)]
  congr 1
  · rw [← first_density a d μ ht hA]; simp [beam,first]
  · apply Finset.sum_congr rfl
    intro p hp
    have hlt : p.1 < t := lt_of_le_of_ne (h.supported hp).2 (fun e =>
      h.has_atom hp (measure_mono_null (singleton_subset_iff.mpr e) he))
    rw [h.source_response ha hd hp,response_density _ _ _ _ ⟨(h.supported hp).1,hlt⟩ hA]

lemma represents_at (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (ht : 0 < t) :
    ∀ᵐ ω ∂base a, (state a d μ t ω : Measure ℝ) =
      volume.withDensity (fun x => ENNReal.ofReal (density a d μ t ω x)) := by
  filter_upwards [good ha hd μ,absence (m := intensity a) (mlevel t) (level_zero a t)]
    with ω hw he
  exact hw.represents (zero_lt_one.trans ha.1) hd.le ht he

theorem represents (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    ∀ᵐ w ∂(base a).prod (volume.restrict (Ioi (0:ℝ))), (state a d μ w.2 w.1 : Measure ℝ) =
      volume.withDensity (fun x => ENNReal.ofReal (density a d μ w.2 w.1 x)) := by
  have he : ∀ᵐ w ∂(volume.restrict (Ioi (0:ℝ))).prod (base a), N w.2 (level w.1) = 0 := by
    refine (Measure.ae_prod_iff_ae_ae
      (mlevel_count measurable_snd measurable_fst (measurableSet_singleton 0))).mpr ?_
    exact ae_of_all _ fun t => absence (m := intensity a) (mlevel t) (level_zero a t)
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae he,
    Measure.quasiMeasurePreserving_fst.ae (good ha hd μ),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with w hw hg ht
  exact hg.represents (zero_lt_one.trans ha.1) hd.le ht hw

end StableHeat.Cut
