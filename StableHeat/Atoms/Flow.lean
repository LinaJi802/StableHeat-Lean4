import StableHeat.Statement.CutExponent
import StableHeat.Restart.Seed

/-! On a single set of probability one the density obeys the killed heat
flow up to and including the next effective time. That time is excluded
in the corresponding formula for the right-continuous state. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ : State} {ω : World}

lemma advance_seed {ν : State} (hs : 0 ≤ s) (heq : (ν : Measure ℝ) = rawState a d μ s ω)
    (ht : 0 < t) (x) :
    seed a d ν t x = seed a d μ (s+t) x +
      ∫⁻ p in (later s)ᶜ, carry a d (s+t) x p * bill a d μ ω p ∂N ω := by
  have hu := add_pos_of_nonneg_of_pos hs ht
  have he : heat ν t x = ∫⁻ y, ENNReal.ofReal (heatTest t x y) ∂(ν : Measure ℝ) := by
    simpa [diffuse] using (heat_int ν (s := 0) le_rfl ht x).symm
  have hm := mresponse a d μ (measurable_const (a := s))
    (measurable_const (a := ω)) measurable_id'
  rw [seed,ite_eq_left ht,he,heq,rawState,lintegral_add_measure,first,
    lintegral_smul_measure,smul_eq_mul,heat_int _ hs ht,
    Measure.lintegral_bind hm.aemeasurable (heatTest_data ht x).meas.ennreal_ofReal.aemeasurable,
    mul_add,seed,ite_eq_left hu,survival_add,
    ← lintegral_const_mul' (survival a d t) _ (show survival a d t ≠ ∞ from ENNReal.ofReal_ne_top),
    ← lintegral_indicator (later_meas s).compl]
  congr 1
  · ac_rfl
  · exact lintegral_congr (fun p => earlier_response _ _ _ _ ht _ _)

lemma Good.off_effective (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (ht : 0 < t)
    (he : ∀ p ∈ h.points t, p.1 ≠ t) :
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
    have hlt : p.1 < t := lt_of_le_of_ne (h.supported hp).2 (he p hp)
    rw [h.source_response ha hd hp,response_density _ _ _ _ ⟨(h.supported hp).1,hlt⟩ hA]


lemma Good.density_flow (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (ht : s < t) (he : ∀ p ∈ h.points t, p.1 < t → p.1 ≤ s) (x) :
    density a d μ t ω x = fade a d (t-s) * M (t-s) x (state a d μ s ω) := by
  have hh := sub_pos.mpr ht
  have hr := advance_seed hs (h.raw ha hd s) hh x
  rw [add_sub_cancel] at hr
  have hv : seed a d (state a d μ s ω) (t-s) x = limit a d μ ω t x := by
    refine hr.trans ?_
    rw [← lintegral_indicator (later_meas s).compl]
    refine Eq.trans ?_ (congrFun (congrFun (congrFun (fixed ha d μ) ω) t) x)
    refine congrArg (_ + ·) (lintegral_congr_ae ?_)
    filter_upwards [h.marks] with p hp
    by_cases hps : p ∈ (later s)ᶜ
    · exact indicator_of_mem hps _
    rw [indicator_of_notMem hps]
    by_cases hc : 0 < p.1 ∧ p.1 < t
    · have hb : bill a d μ ω p = 0 := by
        by_contra hn
        have hi : p ∈ h.points t :=
          h.mem.mpr ⟨⟨⟨hc.1,hc.2.le⟩,pos_iff_ne_zero.mpr hn⟩,hp.2.1.1⟩
        exact hps (show p ∈ (later s)ᶜ by simp [not_lt.mpr (he p hi hc.2)])
      change 0 = carry a d t x p * bill a d μ ω p
      rw [hb,mul_zero]
    · simp only [carry,ite_eq_right hc,zero_mul]
  rw [density,← hv,seed,ite_eq_left hh,survival,heat,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal (M_nn hh _ _)]
  rfl

end StableHeat.Cut

